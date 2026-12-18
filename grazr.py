"""grazr — rotate to a fresh Claude account before the current one runs out.

Entry points: statusline (Claude's status-line command, after every message),
decide (detached from it), tag (a Herdr event), install, uninstall and swap
(Herdr actions; swap also takes an account name from the command line), enrol
and status (popup panes). All Herdr I/O lives here.
Claude's own files live in claude.py, the accounts grazr enrolled in
accounts.py, where credentials are kept in stores.py, and the decision itself
is core.decide.
"""

import contextlib
import fcntl
import getpass
import json
import math
import os
import platform
import shlex
import subprocess
import sys
import termios
import time
import tty
from collections import namedtuple
from datetime import datetime, timezone

import accounts
import atomic
import claude
import core
import stores

# `account_thresholds` maps an account name, as written in ACCOUNTS, to the
# thresholds it sets for itself. `return_margin` is how many points above its
# threshold a parked account needs before going back for its week is worth a swap;
# None never goes back.
# `alert_command` is run, detached, with a title and a text when grazr refuses
# something nobody is watching it refuse; "" runs nothing.
Config = namedtuple(
    "Config",
    "thresholds accounts enabled dry_run account_thresholds return_margin alert_command",
    defaults=({}, core.RETURN_MARGIN, ""),
)

Runtime = namedtuple("Runtime", "paths store state_dir config")

DEFAULT_CONFIG = """\
# Rotate when a limit group has less than this percent left.
REMAINING_SESSION=15     # the 5-hour window
REMAINING_WEEKLY=10      # weekly windows, incl. per-model ones
# One account can keep its own, e.g. a reserve on one you also chat on:
# REMAINING_WEEKLY_personal=30

# Points above its threshold a parked week needs before going back for it,
# or off: never go back (another tool places the accounts).
RETURN_MARGIN=10

# Preference order. First account with headroom wins.
ACCOUNTS=""

ENABLED=1
DRY_RUN=0                # 1 = log the decision, do not swap

# Run with a title and a text when grazr refuses to save a login under the
# wrong account's name, e.g. ALERT_COMMAND="notify-send".
# ALERT_COMMAND=""
"""

_THRESHOLD_KEYS = {"REMAINING_SESSION": ("session", 15), "REMAINING_WEEKLY": ("weekly", 10)}
# RESERVE_DAILY_<name> once held an owner's use a day, worked out here. Another tool
# says what an account keeps now (`keep`, below), so the setting is read and
# ignored: an older config.env still loads.
RESERVE_DAILY = "RESERVE_DAILY"
# Another tool that knows what an account must keep for its owner says so here,
# in the state directory, as {"keep": {"<name>": {"left": <points>, "until": <unix
# seconds>}}}: grazr counts the account as having no room while it shows `left`
# or less, and works out no reserve of its own. Within a week what an account
# keeps only falls, so an old figure holds more, never less, and it holds however
# old the file is, until `until`, its week's end. Then only the account's own
# thresholds hold, as for one the file does not name: the tool says nothing of a
# week no one has read, which has the room. An entry grazr cannot read keeps
# its account off, and so does a file with no "keep" at all that names the
# account under "daily": that tool left the reserve to grazr. With "at_reserve":
# {"<name>": unix seconds} it keeps an enrolled account off until then, whatever
# its snapshot here shows: a tool that reads every machine knows of use since.
# That holds however old the file is, since it ends by itself, but only up to a
# week and a day after the file was written. With "put_back": {"<name>":
# {"week": <unix seconds>, "at": <unix seconds>, "since": <unix seconds>}} it says
# a limit reset its owner used put the account's weekly window ending `week` back
# to full at `at`: from then the first figure of a session that has changed since
# is the week's, whatever the record shows, unless this machine saw that window
# put back since `since`, the same reset (see `_early_resets`). Which week a reset
# put back, and how far apart two machines can see it, are the tool's to say:
# grazr matches the window as told and works out neither (tl-pgvt).
RESERVE_FILE = "reserve.json"
# A week put back early as RESERVE_FILE tells it: `window` is its (group,
# resets_at) key, `at` when the reset was used, `since` the earliest a put-back of
# it seen here is the same one.
PutBack = namedtuple("PutBack", "window at since")
KEEP_OFF_MOST_SECONDS = 8 * 24 * 60 * 60
_FLAG_KEYS = (("ENABLED", True), ("DRY_RUN", False))
# A margin past half the window would rule out going back for good.
RETURN_MARGIN_CEILING = 50
# RETURN_MARGIN=off never goes back for a week that ends sooner: for a fleet whose
# accounts another tool places, so grazr moves only off one below its thresholds.
RETURN_MARGIN_OFF = "off"

LOG = "grazr.log"
# When each refusal to save a login under the wrong name was last reported, by
# the pair of accounts, so a standing one is reported once a day and not on every
# message of every pane.
WRONG_LOGIN_FILE = "wrong-login.json"
WRONG_LOGIN_AGAIN_SECONDS = 24 * 60 * 60
# Names the account of a session started on one of its own, its key handed to
# Claude alone while the machine stays on another (the fleet's
# `fleethost claude-as`). The key never reaches the status line; this name does.
SESSION_ACCOUNT_ENV = "GRAZR_SESSION_ACCOUNT"
PREVIOUS_STATUSLINE = "statusline.previous.json"
UNREADABLE_PENDING = "statusline.unreadable.json"
# Only a live session can miss twice, so the armed set never needs to be large.
UNREADABLE_PENDING_CAP = 64
# No Claude version is the empty string, so it marks a session that has
# carried limits and can never be a renamed field.
PROVEN = ""

TAG = "grazr"
ESCAPE = "\x1b"
CLOSE_KEYS = (ESCAPE, "q", "\r", "\n", "")

# Telling the user is worth a moment, but not a stuck status line.
NOTIFY_TIMEOUT_SECONDS = 5
# A toast that did not appear is tried again, but not on every message.
NOTICE_RETRY_SECONDS = 60
# A rotation reports to every Claude pane, so none of them may hang.
TAG_TIMEOUT_SECONDS = 5
STATUSLINE_TIMEOUT_SECONDS = 5


def notify(title, body, spawn=subprocess.run):
    """Herdr's own toast. Returns whether it was actually shown.

    `herdr notification show` exits 0 even when nothing appears: toasts are off
    by default (`[ui.toast] delivery`), a toast already on screen returns busy,
    and there is a rate limit. Treating that as success would leave the user
    never told, so the caller gets the truth.

    An in-app toast is a 3 second blink whatever the sound: the API path pins
    the kind to UpdateInstalled and only the delivery mode changes how long it
    lasts. Users who want to read it set `delivery = "system"` or `"terminal"`
    in Herdr, which is why the body stays short enough for either and why it
    makes a sound: grazr only speaks up for a swap, a restriction, or having
    nowhere left to go.
    """
    herdr = os.environ.get("HERDR_BIN_PATH")
    if not herdr:
        return False
    try:
        completed = spawn(
            [herdr, "notification", "show", title, "--body", body, "--sound", "request"],
            capture_output=True,
            text=True,
            timeout=NOTIFY_TIMEOUT_SECONDS,
        )
        return json.loads(completed.stdout)["result"]["shown"] is True
    except (OSError, ValueError, KeyError, TypeError, subprocess.TimeoutExpired):
        return False


def tag_all(name, spawn=subprocess.run):
    """Publish the active account to every Claude pane as the `$grazr` token.

    Herdr shows it only where the user's own sidebar row names `$grazr`, so
    without that row nothing appears. Best-effort: a tag is never worth
    failing a rotation over.
    """
    for pane_id, tokens in _claude_panes(spawn):
        if tokens.get(TAG) != name:
            tag_pane(pane_id, name, spawn)


def tag_pane(pane_id, name, spawn=subprocess.run):
    """One pane, unless it is being read. Herdr can snap a scrolled viewport
    back to the bottom when it repaints metadata, and a pane nobody was
    watching must not jump because another pane rotated."""
    if not pane_id or _is_scrolled(pane_id, spawn):
        return
    _herdr(spawn, "pane", "report-metadata", pane_id, "--source", TAG,
           "--token", "%s=%s" % (TAG, name))


def _claude_panes(spawn):
    """(pane id, current tokens) for every pane running Claude, and nothing for
    the other agents: they spend no Claude account."""
    answer = _herdr(spawn, "agent", "list")
    try:
        agents = json.loads(answer)["result"]["agents"]
    except (KeyError, TypeError, ValueError):
        return []
    return [
        (entry.get("pane_id"), entry.get("tokens") or {})
        for entry in agents
        if isinstance(entry, dict) and entry.get("agent") == "claude" and entry.get("pane_id")
    ]


def _is_scrolled(pane_id, spawn):
    answer = _herdr(spawn, "pane", "get", pane_id)
    try:
        scroll = json.loads(answer)["result"]["pane"]["scroll"]
        return scroll["offset_from_bottom"] > 0
    except (KeyError, TypeError, ValueError):
        # Repainting a pane someone is reading is the worse mistake, so an
        # unreadable answer counts as scrolled.
        return True


def _herdr(spawn, *arguments):
    """Returns stdout, or "" for anything that went wrong."""
    herdr = os.environ.get("HERDR_BIN_PATH")
    if not herdr:
        return ""
    try:
        completed = spawn(
            [herdr, *arguments],
            capture_output=True,
            text=True,
            timeout=TAG_TIMEOUT_SECONDS,
        )
    except (OSError, subprocess.TimeoutExpired):
        return ""
    return completed.stdout if completed.returncode == 0 else ""


def act_on(decision, runtime, active_id, limits, enrolled=(), now=None):
    """Carry out what core.decide concluded, and report it. Returns the line
    that goes to stdout, which Herdr keeps in `herdr plugin log`."""
    paths, store, state_dir, config = runtime
    dry_run = config.dry_run
    if decision == "stay":
        return None

    def name_of(identifier):
        return _name_of(enrolled, identifier)

    if decision == "unenrolled":
        line = "Nothing to rotate to. Enrol a second account and list it in ACCOUNTS"
        announced = _announce_once(
            state_dir, "unenrolled", "grazr: no second account", line
        )
        return line if announced else None

    if decision == "exhausted":
        # Below your thresholds, not cut off by the server: these accounts still
        # serve requests, so saying they are spent would stop you working for
        # no reason.
        readings = {entry.id: entry.snapshot for entry in enrolled}
        readings[active_id] = limits
        line = "Every account is below your thresholds, earliest reset %s" % _earliest_reset(
            runtime, now or datetime.now(timezone.utc), readings, enrolled
        )
        # Keyed on the line, so a change of window earns its own announcement.
        announced = _announce_once(state_dir, line, "grazr: every account is low", line)
        return line if announced else None

    kind, payload = decision

    if kind == "override":
        line = (
            "%s in settings.json puts Claude on API-key auth, so a swap changes nothing"
            % payload
        )
        announced = _announce_once(
            state_dir, "override:%s" % payload, "grazr: not rotating", line
        )
        return line if announced else None

    next_id = payload
    if dry_run:
        return "DRY_RUN: would rotate %s -> %s" % (name_of(active_id), name_of(next_id))

    note = claude.rotate(paths, store, active_id, next_id, limits)
    accounts.mark_first_reading_due(paths, next_id)
    now = now or datetime.now(timezone.utc)
    per_account = _own_thresholds(runtime, enrolled, now)
    own = core.thresholds_of(active_id, config.thresholds, per_account)
    low = core.shortfall(limits or [], now, own)
    if low:
        why = ", %s %d%% < %d%%" % (low.group, low.remaining, own[low.group])
    elif core.expiring_sooner(
        limits or [], active_id, enrolled, now, config.thresholds, per_account, config.return_margin
    ) == next_id:
        why = ", its week ends sooner"
    else:
        why = ""
    line = "Rotated %s -> %s%s%s" % (name_of(active_id), name_of(next_id), why, note or "")
    shown = notify(
        "grazr: now on %s" % name_of(next_id),
        "Remote Control needs /remote-control per pane",
    )
    # A rotation resolves every open situation, so a record left behind would
    # silence it the next time it is real. A pane that sends no limits stays
    # blind on the new account, so that record is kept.
    notices = {
        key: seen for key, seen in _read_notices(state_dir).items() if key.startswith("unreadable:")
    }
    notices[line] = _tried(shown)
    _write_notices(state_dir, notices)
    return line


def _name_of(accounts, identifier):
    """The name enrolment gave an account, or its id when grazr never saw it."""
    return {entry.id: entry.name for entry in accounts}.get(identifier, identifier)


def _per_account(config, enrolled, kept=None, held_off=None):
    """The thresholds accounts set for themselves, keyed by id as core takes
    them. config.env knows an account by the name enrolment gave it. Only a
    name in ACCOUNTS can set any, and ACCOUNTS is what `enrolled` is loaded
    from, so every account that sets one is found here. `kept` maps an id to
    what RESERVE_FILE says it keeps: it has no room while it shows that or
    less, whatever its own threshold, which holds as the floor. An id in
    `held_off` is kept off altogether, see core.HELD_OFF."""
    out = {}
    for entry in enrolled:
        own = dict(getattr(config, "account_thresholds", {}).get(entry.name, {}))
        if entry.id in (kept or {}):
            floor = own.get("weekly", config.thresholds["weekly"])
            own["weekly"] = min(core.HELD_OFF, max(floor, kept[entry.id] + 1))
        if entry.id in (held_off or ()):
            own["weekly"] = core.HELD_OFF
        if own:
            out[entry.id] = own
    return out


def _kept(state_dir, enrolled, now):
    """What each enrolled account RESERVE_FILE names keeps, by id."""
    keep = _reserve_file(state_dir, now)[0]
    return {entry.id: keep[entry.name] for entry in enrolled if entry.name in keep}


def _reserve_file(state_dir, now):
    """RESERVE_FILE: what each account it names keeps this week (100, all of it,
    where it cannot be read), when each account it keeps off is free again, and
    each week put back early (`_put_backs`), by name. Nothing from a file that is
    not what it should be."""
    path = os.path.join(state_dir, RESERVE_FILE)
    try:
        written = os.path.getmtime(path)
        with open(path) as handle:
            measured = json.load(handle)
    except (OSError, ValueError):
        return {}, {}, {}
    if not isinstance(measured, dict):
        return {}, {}, {}
    keep, at_reserve = measured.get("keep"), measured.get("at_reserve")
    kept = {}
    if "keep" not in measured:
        # An older tool, which left the reserve to grazr: it names under
        # "daily" the accounts that have one.
        older = measured.get("daily")
        kept = {name: 100 for name in (older if isinstance(older, dict) else ())}
    for name, told in (keep.items() if isinstance(keep, dict) else ()):
        left, until = (told.get("left"), told.get("until")) if isinstance(told, dict) else (None, None)
        if not (_number(left) and 0 <= left <= 100 and _number(until) and until <= written + KEEP_OFF_MOST_SECONDS):
            kept[name] = 100
        elif now.timestamp() < until:
            kept[name] = math.ceil(left)
    return (
        kept,
        {
            name: datetime.fromtimestamp(until, timezone.utc)
            for name, until in (at_reserve.items() if isinstance(at_reserve, dict) else ())
            if _number(until) and written < until <= written + KEEP_OFF_MOST_SECONDS
        },
        _put_backs(measured.get("put_back")),
    )


def _put_backs(told):
    """RESERVE_FILE's "put_back": each week put back early, by name, as a
    PutBack, just as told. None that is not what it should be."""
    out = {}
    for name, back in (told.items() if isinstance(told, dict) else ()):
        week, at, since = (back.get(key) for key in ("week", "at", "since")) if isinstance(back, dict) else (None,) * 3
        if all(_number(value) for value in (week, at, since)) and since <= at < week:
            out[name] = PutBack(
                ("weekly", datetime.fromtimestamp(week, timezone.utc)),
                datetime.fromtimestamp(at, timezone.utc),
                datetime.fromtimestamp(since, timezone.utc),
            )
    return out


def _unseen(told, key, back):
    """Whether `told`, a PutBack, is of window `key` and a put-back this machine
    has not seen: one `back` (`early_resets`) has of it since `told.since` is the
    same reset."""
    seen = back.get(key)
    return told is not None and key == told.window and (seen is None or seen < told.since)


def _number(value):
    return isinstance(value, (int, float)) and not isinstance(value, bool)


def _held_off(state_dir, enrolled, now):
    """When each enrolled account RESERVE_FILE keeps off is free again, by id."""
    until = _reserve_file(state_dir, now)[1]
    return {entry.id: until[entry.name] for entry in enrolled if now < until.get(entry.name, now)}


def _own_thresholds(runtime, enrolled, now=None):
    """_per_account, with what each account keeps, and those kept off."""
    paths, _, state_dir, config = runtime
    now = now or datetime.now(timezone.utc)
    return _per_account(config, enrolled, _kept(state_dir, enrolled, now), _held_off(state_dir, enrolled, now))


def _moved(decision, dry_run):
    """Whether a credential actually changed hands, which is the only thing
    worth repainting the panes for."""
    return not dry_run and isinstance(decision, tuple) and decision[0] == "rotate"


def _earliest_reset(runtime, now, readings, enrolled):
    """When the first of these accounts could take over again, which one, and
    what holds it back, as a local weekday and clock time since it ends up in
    a toast. "unknown" when nothing says.

    Each account is held to what holds it in the decision, _own_thresholds:
    its own thresholds, what RESERVE_FILE says it keeps, and whether it is
    kept off. Only kept off is a time here, not HELD_OFF: no reading clears
    it, but it ends when the file says. A spent window is one core.spent
    names. A healthy window reopening leaves every account as spent as it
    was, so quoting its reset promises a wait that changes nothing, and a
    spent one with no reset time keeps its account out entirely rather than
    let a sibling window speak for it. An account is free once the last of
    what holds it has ended, so that one speaks for it, and the first free
    wins."""
    _, _, state_dir, config = runtime
    held_off = _held_off(state_dir, enrolled, now)
    per_account = _per_account(config, enrolled, _kept(state_dir, enrolled, now))
    freed = []
    for identifier, snapshot in readings.items():
        if not isinstance(snapshot, list) and identifier not in held_off:
            continue  # never read here, and nothing says when it is let back
        windows = snapshot if isinstance(snapshot, list) else []
        spent = core.spent(windows, now, core.thresholds_of(identifier, config.thresholds, per_account))
        if any(entry.resets_at is None for entry in spent):
            continue
        holds = [(entry.resets_at, "%s window" % entry.group, identifier) for entry in spent]
        if identifier in held_off:
            holds.append((held_off[identifier], "kept off", identifier))
        if holds:
            freed.append(max(holds))
    if not freed:
        return "unknown"
    when, why, identifier = min(freed)
    return "%s (%s, %s)" % (when.astimezone().strftime("%a %H:%M"), _name_of(enrolled, identifier), why)


def _announce_once(state_dir, key, title, body):
    """Report a situation once, across two channels that fail differently.

    The plugin log is the durable record and must not depend on the toast:
    Herdr's toasts are off by default. The toast is ephemeral and Herdr drops it
    while another is on screen, so it is retried until it is really shown, a
    minute apart: each try spawns Herdr, and with toasts off every message of
    every pane would pay for one.

    Returns whether this situation is new, which is what earns a log line. The
    branches that call it are reached on every message of every pane, and two
    panes reaching a new situation together would both call it new, so the
    store is read and written under a lock. Every open situation is kept, or
    two of them would evict each other and toast in turns.
    """
    with _file_lock(os.path.join(state_dir, "notices.lock")) as held:
        if not held:
            return False
        notices = _read_notices(state_dir)
        if key in notices:
            tried = notices[key]
            if tried is not True and _now() - (tried or 0) >= NOTICE_RETRY_SECONDS:
                notices[key] = _tried(notify(title, body))
                _write_notices(state_dir, notices)
            return False
        notices[key] = _tried(notify(title, body))
        _write_notices(state_dir, notices)
        return True


def _tried(shown):
    """True once the toast appeared, else when it was last tried, so the next
    try waits. Older stores hold False there, which reads as never tried."""
    return True if shown else _now()


def _now():
    return datetime.now(timezone.utc).timestamp()


def _read_notices(state_dir):
    try:
        with open(os.path.join(state_dir, "notices.json")) as handle:
            notices = json.load(handle)
    except (OSError, ValueError):
        return {}
    return notices if isinstance(notices, dict) else {}


def _write_notices(state_dir, notices):
    atomic.write(os.path.join(state_dir, "notices.json"), json.dumps(notices))


def load_config(path):
    """Parse config.env, seeding it on first run. Every problem names its key:
    a threshold typo that silently defaulted would rotate at the wrong moment."""
    if not os.path.exists(path):
        _seed_config(path)

    settings = {}
    with open(path) as handle:
        for number, line in enumerate(handle, start=1):
            tokens = shlex.split(line, comments=True)
            if not tokens:
                continue
            # A quoted value survives as one token, so leftovers mean it was
            # unquoted, and every name after the first would be lost.
            if len(tokens) >= 3 and tokens[1] == "=":
                key, value, leftover = tokens[0], tokens[2], tokens[3:]
            else:
                key, separator, value = tokens[0].partition("=")
                leftover = tokens[1:]
                if not separator or not key:
                    raise ValueError("%s line %d: expected KEY=value" % (path, number))
            if leftover:
                raise ValueError(
                    '%s line %d: quote the value, as in %s="%s"'
                    % (path, number, key, " ".join([value] + leftover))
                )
            if key in settings:
                raise ValueError("%s line %d: %s is set twice" % (path, number, key))
            settings[key] = value

    # An omitted setting takes the documented default. A misspelt one is
    # rejected below, so a typo can never quietly become a default.
    thresholds = {}
    for key, (group, default) in _THRESHOLD_KEYS.items():
        thresholds[group] = _percent(settings.pop(key, None), key, default)
    return_margin = settings.pop("RETURN_MARGIN", None)
    if return_margin != RETURN_MARGIN_OFF:
        return_margin = _percent(return_margin, "RETURN_MARGIN", core.RETURN_MARGIN, RETURN_MARGIN_CEILING)
    else:
        return_margin = None
    flags = [_flag(settings.pop(key, None), key, default) for key, default in _FLAG_KEYS]
    accounts = shlex.split(settings.pop("ACCOUNTS", "") or "")
    alert_command = settings.pop("ALERT_COMMAND", "") or ""
    try:
        shlex.split(alert_command)
    except ValueError as error:
        raise ValueError("ALERT_COMMAND will not split into a command: %s" % error)
    if len(set(accounts)) != len(accounts):
        raise ValueError("ACCOUNTS lists the same account twice: %s" % " ".join(accounts))

    # REMAINING_WEEKLY_<name> holds one account to a threshold of its own. The
    # name is the one in ACCOUNTS, character for character, dots and dashes
    # included: grazr reads this file itself, never through a shell. One that
    # is not in ACCOUNTS is refused, since a misspelt name would be a reserve
    # that never holds.
    account_thresholds = {}
    for key in sorted(settings):
        for prefix, (group, _) in _THRESHOLD_KEYS.items():
            if not key.startswith(prefix + "_"):
                continue
            name = key[len(prefix) + 1:]
            if name not in accounts:
                raise ValueError("%s sets a threshold for %r, which is not in ACCOUNTS" % (key, name))
            account_thresholds.setdefault(name, {})[group] = _percent(settings.pop(key), key, None)
        if key.startswith(RESERVE_DAILY + "_"):
            settings.pop(key)  # retired, see RESERVE_DAILY
    if settings:
        raise ValueError("Unknown setting(s): %s" % ", ".join(sorted(settings)))

    return Config(
        thresholds=thresholds,
        accounts=accounts,
        enabled=flags[0],
        dry_run=flags[1],
        account_thresholds=account_thresholds,
        return_margin=return_margin,
        alert_command=alert_command,
    )


def _seed_config(path):
    os.makedirs(os.path.dirname(path) or ".", exist_ok=True)
    try:
        with open(path, "x") as handle:
            handle.write(DEFAULT_CONFIG)
    except FileExistsError:
        pass


def _percent(value, key, default, ceiling=100):
    if value is None:
        return default
    try:
        number = int(value)
    except ValueError:
        raise ValueError("%s must be a whole percent, got %r" % (key, value))
    if not 0 <= number <= ceiling:
        raise ValueError("%s must be between 0 and %d, got %d" % (key, ceiling, number))
    return number


def _flag(value, key, default):
    if value is None:
        return default
    if value not in ("0", "1"):
        raise ValueError("%s must be 0 or 1, got %r" % (key, value))
    return value == "1"


def read_key(stream=None):
    """One keypress, no Enter, so Esc can close a pane. Falls back to a line
    when stdin is not a terminal, which is how the tests drive it."""
    stream = stream or sys.stdin
    if not stream.isatty():
        line = stream.readline()
        return line.strip()[:1].lower() if line.strip() else ESCAPE

    descriptor = stream.fileno()
    saved = termios.tcgetattr(descriptor)
    try:
        tty.setraw(descriptor)
        key = stream.read(1)
    finally:
        termios.tcsetattr(descriptor, termios.TCSADRAIN, saved)
    if key == "\x03":
        # Raw mode swallows the signal, so Ctrl+C has to be re-raised by hand.
        raise KeyboardInterrupt
    return key.lower()


def _runtime():
    """Everything an entry point works on, read off the environment once.

    Entry points take one rather than building their own, so a caller can hand
    over a sandbox instead of reaching the real keychain and account files.
    """
    paths, store, state_dir = _paths()
    return Runtime(
        paths=paths, store=store, state_dir=state_dir, config=load_config(_config_path())
    )


def _paths():
    state_dir = os.environ.get("HERDR_PLUGIN_STATE_DIR") or os.path.expanduser("~/.grazr")
    accounts_dir = os.path.join(state_dir, "accounts")
    os.makedirs(accounts_dir, exist_ok=True)
    # With CLAUDE_CONFIG_DIR set, Claude keeps its .claude.json inside that
    # directory rather than in the home directory.
    isolated = os.environ.get("CLAUDE_CONFIG_DIR")
    config_dir = isolated or os.path.expanduser("~/.claude")
    config_path = (
        os.path.join(isolated, ".claude.json") if isolated else os.path.expanduser("~/.claude.json")
    )
    return (
        claude.Paths(
            config_path=config_path,
            config_dir=config_dir,
            accounts_dir=accounts_dir,
        ),
        stores.default_store(isolated, config_dir, state_dir, getpass.getuser()),
        state_dir,
    )


def _config_path():
    directory = os.environ.get("HERDR_PLUGIN_CONFIG_DIR") or os.path.expanduser("~/.grazr")
    return os.path.join(directory, "config.env")


def statusline(runtime=None, payload=None, spawn=subprocess.run, detach=None):
    """Runs inside Claude after every message, with the status-line payload on
    stdin. The bar stays the one configured before grazr. Claude cancels this
    command when the next update arrives, so the swap runs detached, in
    `decide`, where a kill cannot leave it half done."""
    payload = sys.stdin.read() if payload is None else payload
    runtime = runtime or _runtime()
    paths, store, state_dir, config = runtime
    print(_previous_bar(state_dir, payload, spawn), end="", flush=True)

    if not config.enabled:
        return 0
    own = os.environ.get(SESSION_ACCOUNT_ENV)
    if own:
        return _record_own_account(runtime, payload, own)
    _keep_parked_current(runtime)
    limits = claude.statusline_limits(payload)
    if limits is None:
        _warn_unreadable(state_dir, payload)
        return 0
    _disarm_unreadable(state_dir, payload)
    active = claude.active_account(paths)
    if active is None:
        _report_signed_out(state_dir)
        return 0
    enrolled = accounts.load(paths, [])
    if _left_behind(limits, active, enrolled, accounts.first_reading_due(paths, active)):
        return 0
    now = datetime.now(timezone.utc)
    with _file_lock(os.path.join(state_dir, "readings.lock"), wait=True):
        previous = _latest_reading(paths, active)
        name = _name_of(enrolled, active)
        _log_leftovers(state_dir, now, name, core.replaced(previous, limits, now))
        previous, limits_now = _early_resets(runtime, payload, active, name, previous, limits, now)
        limits = core.merged(previous, limits_now, now)
        # An idle pane repeats an old figure every minute, and a payload can
        # lack a window that ran out while the account was parked. Either can
        # be the first payload after a swap. Only a reading that lowers a
        # window or opens one is a turn on the new account.
        if core.moved(previous, limits) and accounts.first_reading_due(paths, active):
            _log(state_dir, now, "First reading on %s after the swap: %s" % (name, _cost(previous, limits)))
            accounts.mark_first_reading_due(paths, active, due=False)
        accounts.record_snapshot(paths, active, limits)
        _put_back_parked(runtime, now)
        # A parked account is the one grazr chose to leave, so what its window
        # had left when it ran out is the number that says whether leaving was
        # right. Nobody reads for it, so its record is checked here instead,
        # read again under the lock: the copy loaded above may predate a pane
        # that logged the same leftover a moment ago.
        for parked in accounts.load(paths, []):
            if parked.id == active or not isinstance(parked.snapshot, list):
                continue
            expired = core.replaced(parked.snapshot, [], now)
            if expired:
                _log_leftovers(state_dir, now, parked.name, expired)
                accounts.record_snapshot(paths, parked.id, core.merged(parked.snapshot, [], now))
    per_account = _own_thresholds(runtime, enrolled, now)
    if not core.needs_rotation(
        limits, now, core.thresholds_of(active, config.thresholds, per_account)
    ) and not core.expiring_sooner(
        limits, active, enrolled, now, config.thresholds, per_account, config.return_margin
    ):
        return 0
    if not any(entry.id == active for entry in enrolled):
        _report_unenrolled_active(state_dir, active)
        return 0
    (detach or (lambda: _detach_decide(state_dir)))()
    return 0


def _record_own_account(runtime, payload, name):
    """The status line of a session on an account of its own (SESSION_ACCOUNT_ENV)
    while the machine stays on another. Its reading is that account's, so it is
    recorded under it, as a session on the machine's account records its own.
    Nothing else: the live login is the machine's, so parking it is the machine's
    sessions' to do, and the session can't be moved, so its reading never swaps
    the machine."""
    paths, _, state_dir, _ = runtime
    account = next((entry.id for entry in accounts.load(paths, []) if entry.name == name), None)
    if account is None:
        line = "A session names %s as its own account, which is not enrolled, so its usage is not recorded" % name
        if _announce_once(state_dir, "unenrolled-own:%s" % name, "grazr: account not enrolled", line):
            _log(state_dir, datetime.now(timezone.utc), line)
        return 0
    limits = claude.statusline_limits(payload)
    if limits is None:
        return 0
    now = datetime.now(timezone.utc)
    with _file_lock(os.path.join(state_dir, "readings.lock"), wait=True):
        previous = _latest_reading(paths, account)
        _log_leftovers(state_dir, now, name, core.replaced(previous, limits, now))
        previous, limits_now = _early_resets(runtime, payload, account, name, previous, limits, now)
        accounts.record_snapshot(paths, account, core.merged(previous, limits_now, now))
    return 0


LIVE_SEEN_FILE = "live-seen.json"

# Each session's weekly figures, by account, and when each last changed: what
# tells a session that has made a request since a week was put back early from
# one idle since, which repeats the old week.
WEEKLY_SEEN_FILE = "weekly-seen.json"


def _early_resets(runtime, payload, active, name, previous, limits, now):
    """`previous` and `limits` as `core.merged` takes them, once an account's
    week may have been put back early by a limit reset. That leaves the week's
    reset time alone, so the record's lowest figure would stand until the week
    ends, and the reset would look unused. A session whose own figure rises
    puts the week back now; RESERVE_FILE's "put_back" puts it back when a tool
    that saw it says, for the first session that has changed since. Either way
    the record's figure gives way to that session's, and from then a session
    counts only once its figure has changed, and not when it fell from one it
    showed before the put-back (`core.fell`: a session sent on after its stop
    at Claude's limit shows the old week once). Run under the readings lock."""
    paths, _, state_dir, _ = runtime
    try:
        session = json.loads(payload).get("session_id")
    except (ValueError, AttributeError):
        session = None
    back = accounts.early_resets(paths, active)
    told = _reserve_file(state_dir, now)[2].get(name)
    if not session or not isinstance(session, str):
        return previous, limits
    path = os.path.join(state_dir, WEEKLY_SEEN_FILE)
    try:
        with open(path) as handle:
            book = json.load(handle)
        if not isinstance(book, dict):
            book = {}
    except (OSError, ValueError):
        book = {}
    before = _weekly_mine(book.get(active, {}).get(session))
    mine = core.seen(before, limits, now)
    rose = core.rises(before, limits, back)
    put = {key: now for key in rose}
    for key, (_, changed) in mine.items():
        if _unseen(told, key, back) and changed >= told.at and not core.fell(before, mine, key, told.at):
            put.setdefault(key, told.at)
    if put:
        back.update(put)
        accounts.record_early_resets(paths, active, back, now)
        figures = {(entry.group, entry.resets_at): entry.remaining for entry in limits}
        for (group, resets_at), at in sorted(put.items()):
            _log(state_dir, now, "%s's %s window ending %s was put back early at %s: %d%% left" % (
                name, group, resets_at.astimezone().strftime("%a %H:%M"),
                at.astimezone().strftime("%a %H:%M"), figures[(group, resets_at)]))
    if mine != before:
        book.setdefault(active, {})[session] = _weekly_stored(mine)
        for account in list(book):
            sessions = book[account] if isinstance(book[account], dict) else {}
            for other in list(sessions):
                live = {key: value for key, value in _weekly_mine(sessions[other]).items() if key[1] > now}
                if live:
                    sessions[other] = _weekly_stored(live)
                else:
                    sessions.pop(other)
            if sessions:
                book[account] = sessions
            else:
                book.pop(account)
        try:
            atomic.write(path, json.dumps(book))
        except OSError:
            pass
    return core.put_back(previous, limits, mine, back, set(put), before)


def _put_back_parked(runtime, now):
    """A parked account whose week RESERVE_FILE's "put_back" says was put back
    early: no session here is on it to see its figure rise, so its snapshot
    still shows the old week, spent, and refuses every move back onto it until
    the week ends. The snapshot's figure of that week becomes all of it, once,
    and `early_resets` keeps when, so a session idle since that repeats the old
    week leaves it be once the account is active again. A week this machine saw
    put back since `PutBack.since`, the same reset, already reads as it stands.
    The active account is its sessions' to say (`_early_resets`). Run under the
    readings lock."""
    paths, _, state_dir, _ = runtime
    told = _reserve_file(state_dir, now)[2]
    if not told:
        return
    active = claude.active_account(paths)
    for parked in accounts.load(paths, []):
        if parked.name not in told or parked.id == active or not isinstance(parked.snapshot, list):
            continue
        back = accounts.early_resets(paths, parked.id)
        put, snapshot = {}, []
        for entry in parked.snapshot:
            key = (entry.group, entry.resets_at)
            if _unseen(told[parked.name], key, back):
                put[key] = told[parked.name].at
                entry = entry._replace(remaining=100)
            snapshot.append(entry)
        if not put:
            continue
        back.update(put)
        accounts.record_snapshot(paths, parked.id, snapshot)
        accounts.record_early_resets(paths, parked.id, back, now)
        for (group, resets_at), at in sorted(put.items()):
            _log(state_dir, now, "%s's %s window ending %s was put back early at %s, as the reserve file says: 100%% left" % (
                parked.name, group, resets_at.astimezone().strftime("%a %H:%M"), at.astimezone().strftime("%a %H:%M")))


def _put_back_parked_locked(runtime, now):
    """_put_back_parked under the readings lock, for a caller not holding it."""
    state_dir = runtime[2]
    with _file_lock(os.path.join(state_dir, "readings.lock"), wait=True):
        _put_back_parked(runtime, now)


def _weekly_stored(mine):
    return {
        "%s %s" % (group, resets_at.isoformat()): [remaining, changed.isoformat()]
        for (group, resets_at), (remaining, changed) in mine.items()
    }


def _weekly_mine(stored):
    """A session's weekly windows as WEEKLY_SEEN_FILE keeps them, read back.
    Nothing from an entry that is not as it should be."""
    out = {}
    for key, value in (stored.items() if isinstance(stored, dict) else ()):
        try:
            group, resets_at = key.split(" ", 1)
            remaining, changed = value
            out[(group, accounts.parse_time(resets_at))] = (remaining, datetime.fromisoformat(changed))
        except (ValueError, TypeError, AttributeError):
            continue
    return out


def _keep_parked_current(runtime):
    """Park the live credential again when Claude has refreshed it. Each refresh
    replaces the refresh token, so the copy parked at the last swap stops working,
    and a login made outside grazr takes the live one with it: going back to that
    account then signs the pane out (2026-11-16, "OAuth token revoked" on every
    swap back). A change is parked once a second message sees it under the same
    account, so a login caught between writing its credential and its identity is
    never parked under the account it replaces. Never stops the status line."""
    paths, store, state_dir, _ = runtime
    seen_path = os.path.join(state_dir, LIVE_SEEN_FILE)
    try:
        active = claude.active_account(paths)
        live = store.read_live()
        parked = store.read_parked(active) if active else None
        if live is None or parked is None or claude._same_login(live, parked):
            return
        digest = claude._digest(claude._parkable(live))
        try:
            with open(seen_path) as handle:
                seen = json.load(handle)
        except (OSError, ValueError):
            seen = {}
        if seen != {"account": active, "live": digest}:
            atomic.write(seen_path, json.dumps({"account": active, "live": digest}))
            return
        with _rotation_lock(state_dir) as acquired:
            if not acquired or claude._read_swap_marker(paths) is not None:
                return
            live = store.read_live()
            if claude.active_account(paths) != active or live is None:
                return
            if claude._digest(claude._parkable(live)) != digest:
                return
            claude.check_owner(paths, store, live, active)
            store.write_parked(active, claude._parkable(live))
    except claude.WrongLogin as refusal:
        _report_wrong_login(runtime, refusal)
    except (OSError, ValueError, RuntimeError):
        pass


def _log_leftovers(state_dir, now, name, expired):
    for window in expired:
        _log(state_dir, now, "%s %s window reset with %d%% left" % (name, window.group, window.remaining))


def _cost(parked, limits):
    """Each window before and after the first turn on the account, as in
    "session 100% -> 97%". A window not on record when parked was fresh."""
    before = {
        (entry.kind, entry.group, entry.resets_at): entry.remaining
        for entry in (parked if isinstance(parked, list) else [])
    }
    return ", ".join(
        "%s %d%% -> %d%%" % (
            entry.group, before.get((entry.kind, entry.group, entry.resets_at), 100), entry.remaining
        )
        for entry in limits
    )


def _report_unenrolled_active(state_dir, active):
    """A login grazr never enrolled has no account file to keep its reading, so
    the decision would find nothing and stay without a word."""
    line = "This login is not enrolled, so grazr cannot rotate away on its own. Swap by hand or enrol it"
    if _announce_once(state_dir, "unenrolled-active:%s" % active, "grazr: login not enrolled", line):
        _log(state_dir, datetime.now(timezone.utc), line)


def _report_signed_out(state_dir):
    """No account against a live reading means Claude signed out. Logged once
    until something else is, since every message of every pane reaches this."""
    line = "Claude is signed out, so grazr has no account to read for"
    if not _logged_last(state_dir, line):
        _log(state_dir, datetime.now(timezone.utc), line)


def _warn_unreadable(state_dir, payload):
    """A renamed field would leave grazr blind, so a completed turn with no
    limits is worth a warning (a turn that never reached the API has none to
    send). The block is also missing after a resume or a reset, and a resumed
    session repeats the same payload while idle. So a miss only counts when
    the session has more tokens than at its last miss, which takes a turn: a
    reading with limits disarms the session for good, and the warning goes out
    once per version."""
    try:
        sent = json.loads(payload)
        tokens = sent["context_window"]["total_input_tokens"]
        session = sent.get("session_id")
        version = sent.get("version", "unknown")
    except (ValueError, KeyError, TypeError, AttributeError):
        return
    if not isinstance(tokens, int) or tokens <= 0 or not session:
        return
    armed = _pending_unreadable(state_dir)
    # A session that has carried limits before has proven the field name. Its
    # later misses are a window that ran out before the next request, which is
    # what every payload looks like right after a weekly reset.
    last = armed.get(session)
    if last == PROVEN:
        return
    if not isinstance(last, int) or tokens <= last:
        armed[session] = tokens
        if len(armed) > UNREADABLE_PENDING_CAP:
            armed.pop(next(iter(armed)))
        _write_pending_unreadable(state_dir, armed)
        return
    line = "Claude %s sends no rate limits in its status line, so grazr sees no usage" % version
    if _announce_once(state_dir, "unreadable:%s" % version, "grazr: cannot read Claude's usage", line):
        _log(state_dir, datetime.now(timezone.utc), line)


def _disarm_unreadable(state_dir, payload):
    """A reading that carries limits proves the session can read them, for
    good."""
    try:
        session = json.loads(payload).get("session_id")
    except (ValueError, AttributeError):
        return
    if not session:
        return
    armed = _pending_unreadable(state_dir)
    if armed.get(session) != PROVEN:
        armed[session] = PROVEN
        if len(armed) > UNREADABLE_PENDING_CAP:
            armed.pop(next(iter(armed)))
        _write_pending_unreadable(state_dir, armed)


def _pending_unreadable(state_dir):
    """Sessions that have missed, mapped to their token count at the last
    miss, and sessions that have carried limits, mapped to PROVEN. A version
    string from before the token count, or the old list format, starts that
    entry over."""
    try:
        with open(os.path.join(state_dir, UNREADABLE_PENDING)) as handle:
            armed = json.load(handle)
    except (OSError, ValueError):
        return {}
    return armed if isinstance(armed, dict) else {}


def _write_pending_unreadable(state_dir, armed):
    # No lock: a rare arm/disarm race only delays a warning, never invents one.
    atomic.write(os.path.join(state_dir, UNREADABLE_PENDING), json.dumps(armed))


def _detach_decide(state_dir):
    with open(os.path.join(state_dir, LOG), "a") as log:
        subprocess.Popen(
            [sys.executable, os.path.abspath(__file__), "decide"],
            stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=log,
            start_new_session=True,
        )


def decide(runtime=None):
    """Swap if the latest reading says so. Runs detached from the status line
    that recorded it, so Claude cancelling that cannot stop a swap half way."""
    runtime = runtime or _runtime()
    paths, store, state_dir, config = runtime
    now = datetime.now(timezone.utc)
    with _rotation_lock(state_dir) as acquired:
        if not acquired:
            return 0
        active = claude.active_account(paths)
        limits = _latest_reading(paths, active)
        if limits is None:
            return 0
        _put_back_parked_locked(runtime, now)
        enrolled = accounts.load(paths, config.accounts)
        decision = core.decide(
            limits, active, enrolled, now, config.thresholds,
            _own_thresholds(runtime, enrolled, now), config.return_margin,
        )
        # rotate refuses this too, but a raised error suits the person who just
        # pressed a key, not every message of every pane.
        if isinstance(decision, tuple):
            override = claude.settings_auth_override(paths.config_dir)
            if override:
                decision = ("override", override)
        try:
            line = act_on(decision, runtime, active, limits, enrolled, now)
        except claude.WrongLogin as refusal:
            # Standing until the config or the login changes: reported once a
            # day, not on every message.
            _report_wrong_login(runtime, refusal, now)
            line = None
            decision = "stay"
        except RuntimeError as refusal:
            # A busy Claude lock. The next message brings the next try.
            line = "Not rotating: %s" % refusal
            decision = "stay"

    # Two herdr calls per pane, capped at five seconds each, is far too long to
    # hold the lock every other pane is waiting on.
    moved = _moved(decision, config.dry_run)
    if moved:
        tag_all(_name_of(enrolled, decision[1]))
    # A swap is an event and goes in every time. Everything else stands until
    # something changes, and would repeat on every message of every pane.
    if line and (moved or not _logged_last(state_dir, line)):
        _log(state_dir, now, line)
    return 0


def _latest_reading(paths, active):
    return next((entry.snapshot for entry in accounts.load(paths, []) if entry.id == active), None)


def _previous_bar(state_dir, payload, spawn):
    try:
        with open(os.path.join(state_dir, PREVIOUS_STATUSLINE)) as handle:
            command = (json.load(handle)["previous"] or {}).get("command")
    except (OSError, ValueError, KeyError, AttributeError):
        return ""
    # A previous line that calls grazr would call this shim back on every
    # message, without end. An older connect step could save one.
    if not command or claude.runs_grazr(command):
        return ""
    try:
        return spawn(
            command, shell=True, input=payload, capture_output=True, text=True,
            timeout=STATUSLINE_TIMEOUT_SECONDS,
        ).stdout
    except (OSError, subprocess.TimeoutExpired):
        return ""


def _left_behind(limits, active, enrolled, unproven=False):
    """A session keeps reporting the account it left until its next request.
    Such a reading shows that account's windows, by reset time. When the active
    account's own windows reset at other times, that alone tells the reading is
    not its, whatever headroom it shows: the last message before the swap can
    tick the parked figure a shade lower. Headroom only decides it when the
    active account could be the source, since two accounts can share a reset.
    `unproven` says the active account's first reading since the swap is still
    due: until then a reading with a parked account's windows is that account's,
    since the active one may have no windows of its own on record to tell by."""
    windows = {
        (entry.group, entry.resets_at.replace(microsecond=0)): entry.remaining
        for entry in limits
        if entry.resets_at
    }
    if not windows:
        return False
    active_resets = {
        (item.group, item.resets_at.replace(microsecond=0))
        for entry in enrolled
        if entry.id == active and isinstance(entry.snapshot, list)
        for item in entry.snapshot
        if item.resets_at
    }
    could_be_active = not unproven and (not active_resets or bool(active_resets & set(windows)))
    for entry in enrolled:
        if entry.id == active or not isinstance(entry.snapshot, list):
            continue
        parked = {
            (item.group, item.resets_at.replace(microsecond=0)): item.remaining
            for item in entry.snapshot
            if item.resets_at
        }
        if not all(window in parked for window in windows):
            continue
        if not could_be_active or all(
            remaining >= parked[window] for window, remaining in windows.items()
        ):
            return True
    return False


def _host():
    """This machine's name, as its owner would know it from the log or a message."""
    return platform.node() or "this machine"


def _report_wrong_login(runtime, refusal, now=None):
    """Say in grazr.log, and through ALERT_COMMAND, that a login was not saved
    under the wrong account's name: the machine and both accounts, never a token.
    Once a day for the same pair, since the refusal stands until Claude's config
    or its login changes, and every message of every pane meets it."""
    state_dir, config = runtime.state_dir, runtime.config
    now = now or datetime.now(timezone.utc)
    key = "%s %s" % (refusal.saving_as, refusal.holder)
    path = os.path.join(state_dir, WRONG_LOGIN_FILE)
    with _file_lock(path + ".lock", wait=True):
        try:
            with open(path) as handle:
                told = json.load(handle)
            if not isinstance(told, dict):
                told = {}
        except (OSError, ValueError):
            told = {}
        at = time.time()
        told = {
            pair: when for pair, when in told.items()
            if isinstance(when, (int, float)) and at - when < WRONG_LOGIN_AGAIN_SECONDS
        }
        if key in told:
            return False
        told[key] = at
        atomic.write(path, json.dumps(told))
    host = _host()
    _log(state_dir, now, "On %s, %s" % (host, refusal))
    if config.alert_command:
        title = "grazr on %s won't save %s's login as %s" % (host, refusal.holder_name, refusal.saving_name)
        text = (
            "On %s, %s. grazr left %s's saved login as it was, and won't rotate there "
            "until Claude's config and its login name the same account again, as a "
            "/login there does."
            % (host, refusal, refusal.saving_name)
        )
        argv = shlex.split(config.alert_command)
        argv[0] = os.path.expanduser(argv[0])
        _run_alert(argv + [title, text], state_dir)
    return True


def _run_alert(argv, state_dir):
    """Detached, like the decision: a command that reaches another machine must
    not hold up the status line or the rotation lock. What it prints goes to the
    log, where a failing command can be seen."""
    with open(os.path.join(state_dir, LOG), "a") as log:
        try:
            subprocess.Popen(
                argv, stdin=subprocess.DEVNULL, stdout=log, stderr=log, start_new_session=True,
            )
        except OSError as error:
            log.write("ALERT_COMMAND could not run: %s\n" % error)


def _log(state_dir, now, line):
    with open(os.path.join(state_dir, LOG), "a") as handle:
        handle.write("%s %s\n" % (now.astimezone().strftime("%Y-%m-%d %H:%M:%S"), line))


def _logged_last(state_dir, line):
    """Whether the log already ends with this line, timestamp aside."""
    try:
        with open(os.path.join(state_dir, LOG)) as handle:
            return handle.read().rstrip("\n").rsplit("\n", 1)[-1].endswith(" " + line)
    except OSError:
        return False


def _rotation_lock(state_dir):
    """One pane at a time past the threshold. Several panes go idle together
    when a long turn ends, and each would otherwise park over the others."""
    return _file_lock(os.path.join(state_dir, "rotate.lock"))


@contextlib.contextmanager
def _file_lock(path, wait=False):
    # "w" would truncate before flock is even attempted, so a pane that goes on
    # to lose the race still writes to the file.
    handle = open(path, "a")
    try:
        try:
            fcntl.flock(handle, fcntl.LOCK_EX if wait else fcntl.LOCK_EX | fcntl.LOCK_NB)
        except IOError:
            yield False
            return
        yield True
    finally:
        handle.close()


def main(argv):
    try:
        return _dispatch(argv)
    except (KeyboardInterrupt, EOFError):
        # A pane owns the terminal, so a traceback is the last thing to show.
        print("\ncancelled")
        return 130
    except (RuntimeError, ValueError) as error:
        # Every one of these is a refusal grazr raised on purpose -- a busy
        # lock, an unreadable keychain, a credential too long to store, a
        # config line it cannot parse -- and its message is the whole point.
        print("grazr: %s" % error)
        return 1


def _dispatch(argv):
    entry_points = {
        "statusline": statusline, "decide": decide, "install": install, "uninstall": uninstall,
        "status": status, "enrol": enrol, "swap": swap, "tag": tag,
    }
    command = argv[1] if len(argv) > 1 else ""
    if command == "swap" and len(argv) == 3:
        # A named account, from a script or another client. The action passes none.
        return swap(target=argv[2])
    if command not in entry_points:
        print("usage: grazr.py %s" % "|".join(entry_points), file=sys.stderr)
        return 2
    return entry_points[command]()


def tag(runtime=None):
    """Name the account being spent. The pane event carries a pane id and tags
    that pane, so a new pane is not blank until the next rotation. The action
    carries none and tags every pane, which is what you press after adding the
    sidebar row. A pane start is also when to notice that the status line is no
    longer grazr's, since without it grazr sees nothing."""
    paths, _, state_dir, _ = runtime or _runtime()
    active = claude.active_account(paths)
    if active is None:
        return 0
    named = next(
        (entry.name for entry in accounts.load(paths, []) if entry.id == active),
        active,
    )
    pane_id = os.environ.get("HERDR_PANE_ID")
    if pane_id:
        tag_pane(pane_id, named)
    else:
        tag_all(named)
    if not claude.statusline_installed(paths.config_dir, _record_path(state_dir)):
        line = "The status line is not grazr's, so grazr sees no usage. Run install to connect it"
        if _announce_once(state_dir, "statusline-missing", "grazr: status line not connected", line):
            print(line)
    return 0


def install(runtime=None):
    paths, _, state_dir, _ = runtime or _runtime()
    print(claude.install_statusline(paths.config_dir, _record_path(state_dir), _shim_command(state_dir)))
    return 0


def uninstall(runtime=None):
    paths, _, state_dir, _ = runtime or _runtime()
    print(claude.uninstall_statusline(paths.config_dir, _record_path(state_dir)))
    return 0


def _record_path(state_dir):
    return os.path.join(state_dir, PREVIOUS_STATUSLINE)


def _shim_command(state_dir):
    """The status line runs in Claude's environment, not herdr's, so the
    command carries the directories herdr would have set."""
    return "HERDR_PLUGIN_STATE_DIR=%s HERDR_PLUGIN_CONFIG_DIR=%s python3 %s statusline" % (
        shlex.quote(state_dir),
        shlex.quote(os.path.dirname(_config_path())),
        shlex.quote(os.path.abspath(__file__)),
    )


def swap(runtime=None, target=None):
    """A swap the user asked for, from a Herdr key. The active account's
    headroom is not consulted, and ENABLED gates the status line only.

    `target` names the account to move to, by name or id. Any enrolled
    account can be named, in ACCOUNTS or not. One below its thresholds is
    refused, like the key does: the next reading would move off it again."""
    runtime = runtime or _runtime()
    paths, store, state_dir, config = runtime
    now = datetime.now(timezone.utc)
    with _rotation_lock(state_dir) as acquired:
        if not acquired:
            return _refuse_swap("Busy rotating already, try again in a moment")
        active = claude.active_account(paths)
        if active is None:
            return _refuse_swap("Not logged in, nothing to swap from")
        _put_back_parked_locked(runtime, now)
        limits = _latest_reading(paths, active)
        if target is not None:
            enrolled = accounts.load(paths, [])
            next_id = next(
                (entry.id for entry in enrolled if target in (entry.name, entry.id)), None
            )
            if next_id is None:
                return _refuse_swap("No enrolled account is named %s" % target)
            if next_id == active:
                return _refuse_swap("Already on %s" % _name_of(enrolled, active))
            chosen = next(entry for entry in enrolled if entry.id == next_id)
            free_at = _held_off(state_dir, [chosen], now).get(chosen.id)
            if free_at:
                return _refuse_swap(
                    "%s is kept off until %s" % (chosen.name, free_at.astimezone().strftime("%a %H:%M"))
                )
            if core.next_account(
                active, [chosen], now, config.thresholds, _own_thresholds(runtime, enrolled, now)
            ) is None:
                # The next reading would move off it again: two swaps for one
                # message.
                return _refuse_swap(
                    "%s is below your thresholds, earliest reset %s"
                    % (chosen.name, _earliest_reset(
                        runtime, now, {chosen.id: chosen.snapshot}, enrolled
                    ))
                )
        else:
            enrolled = accounts.load(paths, config.accounts)
            next_id = core.next_account(
                active, enrolled, now, config.thresholds, _own_thresholds(runtime, enrolled, now)
            )
        if next_id is None:
            # The account you are on is never a swap target, so its reset says
            # nothing about when this key does something.
            candidates = {
                entry.id: entry.snapshot for entry in enrolled if entry.id != active
            }
            return _refuse_swap(
                "Nothing to swap to, earliest reset %s"
                % _earliest_reset(runtime, now, candidates, enrolled)
            )
        decision = ("rotate", next_id)
        try:
            line = act_on(decision, runtime, active, limits, enrolled, now)
        except claude.WrongLogin as refusal:
            _report_wrong_login(runtime, refusal, now)
            return _refuse_swap(str(refusal))
        except RuntimeError as refusal:
            return _refuse_swap(str(refusal))
        print(line)

    if _moved(decision, config.dry_run):
        tag_all(_name_of(enrolled, next_id))
    _log(state_dir, now, line)
    return 0


def _refuse_swap(reason):
    """The user pressed a key and is watching, so a refusal goes to the screen
    as well as the log."""
    print("grazr: %s" % reason)
    notify("grazr: no swap", reason)
    return 1


def status(runtime=None):
    runtime = runtime or _runtime()
    paths, store, state_dir, config = runtime
    active = claude.active_account(paths)

    print("config: %s" % _config_path())
    margin = config.return_margin
    print("thresholds: %s remaining%s%s\n"
          % (_describe_thresholds(config.thresholds),
             "" if margin == core.RETURN_MARGIN
             else "   return margin off" if margin is None
             else "   return margin %d" % margin,
             "   DRY_RUN" if config.dry_run else ""))

    enrolled = accounts.load(paths, config.accounts)
    per_account = _own_thresholds(runtime, enrolled)
    for account in enrolled:
        marker = "*" if account.id == active else " "
        parked = "parked" if accounts.has_parked_credential(store, account.id) else "NO CREDENTIAL"
        own = core.thresholds_of(account.id, config.thresholds, per_account)
        print("%s %-16s %-14s %s%s" % (
            marker, account.name, parked, _describe(account.snapshot),
            "" if own == config.thresholds else "   own thresholds: %s" % _describe_thresholds(own),
        ))

    for name in config.accounts:
        if not any(account.name == name for account in enrolled):
            print("  %-16s not enrolled, so it is never used" % name)

    print("\nactive account headroom: %s" % _describe(_latest_reading(paths, active)))
    if not claude.statusline_installed(paths.config_dir, _record_path(state_dir)):
        print("  The status line is not grazr's, so grazr sees no usage. Run install to connect it")
    if active and not any(account.id == active for account in enrolled):
        # Enrolled but left out of ACCOUNTS is the likelier mistake, and calling
        # that "not enrolled" sends you off to enrol it a second time.
        if any(account.id == active for account in accounts.load(paths, [])):
            print("  This login is enrolled but missing from ACCOUNTS, so grazr can rotate away but not back")
        else:
            print("  This login is not enrolled, so only a swap by hand moves off it. Enrol it to rotate on its own")

    last = _last_decision(state_dir)
    if last:
        print("\nlast reported: %s" % last)
    print("\n(* = active)   press any key to close")
    read_key()
    return 0


def _last_decision(state_dir):
    notices = _read_notices(state_dir)
    if not notices:
        return None
    key, notified = list(notices.items())[-1]
    return "%s%s" % (key, "" if notified else "  (toast never appeared)")


def _describe_thresholds(thresholds):
    if core.held_off(thresholds):
        return "session %d%% / kept off" % thresholds["session"]
    return "session %d%% / weekly %d%%" % (thresholds["session"], thresholds["weekly"])


def _describe(snapshot):
    if snapshot is None:
        return "no reading yet"
    return ", ".join(
        "%s %d%% left" % (entry.kind, entry.remaining) for entry in snapshot
    ) or "no limits reported"


def enrol(runtime=None):
    # No title here: the pane border already carries it.
    print("  (s) Save the login this machine is using now")
    print("  (l) Log in to another account, without touching the current one")
    print("  (q) Close, or press Esc\n")
    print("choice: ", end="", flush=True)
    choice = read_key()
    print(choice if choice in ("s", "l") else "")
    if choice not in ("s", "l"):
        print("Closed, nothing changed")
        return 0

    runtime = runtime or _runtime()
    paths = runtime.paths
    if choice == "s":
        return _enrol_from(runtime, None)

    source = os.path.abspath(
        os.path.join(paths.accounts_dir, "..", "enrol-%d" % os.getpid())
    )
    os.makedirs(source, mode=0o700, exist_ok=True)
    # Everything after the directory exists is inside the try: an abort at the
    # browser step or the name prompt would otherwise strand a real credential
    # in the keychain under a service name nothing tracks.
    try:
        print("\nLogging in with an isolated config dir, so your current login is untouched.\n")
        try:
            login = subprocess.run(
                ["claude", "auth", "login"], env=dict(os.environ, CLAUDE_CONFIG_DIR=source)
            )
        except FileNotFoundError:
            print("There is no claude on this pane's PATH, so it cannot log you in")
            return 1
        if login.returncode != 0:
            print("Login did not complete")
            return 1
        return _enrol_from(runtime, source)
    finally:
        if not claude.discard_isolated_login(runtime.store, source):
            print("Warning: could not remove the throwaway login from the keychain")


def _enrol_from(runtime, source):
    paths, store, state_dir, _ = runtime
    name = input("account name: ").strip()
    if not name:
        print("A name is required")
        return 1
    try:
        identifier = _enrol_between_rotations(runtime, name, source)
    except RuntimeError as error:
        print("Could not enrol: %s" % error)
        return 1
    print("\nEnrolled %s as %s" % (name, identifier))
    print('Add it to ACCOUNTS in %s' % _config_path())
    print(claude.install_statusline(paths.config_dir, _record_path(state_dir), _shim_command(state_dir)))
    return 0


def _enrol_between_rotations(runtime, name, source):
    """The live login is read in two parts, and a swap between them would park
    one account's credential under the other's name. An isolated login is one
    no swap touches."""
    if source:
        return claude.enrol(runtime.paths, runtime.store, name, source)
    with _rotation_lock(runtime.state_dir) as acquired:
        if not acquired:
            raise RuntimeError("Busy rotating, try again in a moment")
        return claude.enrol(runtime.paths, runtime.store, name, source)


if __name__ == "__main__":
    sys.exit(main(sys.argv))
