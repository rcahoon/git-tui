#!/usr/bin/env python3
"""Terminal UI for browsing the commits and changes of a Git repository."""

import curses
import locale
import os
import re
import signal
import subprocess
import textwrap
import queue
import sys
import termios
import threading
import time
import unicodedata
from collections import OrderedDict, namedtuple

REFRESH_INTERVAL = 2.0
SPINNER_UTF8 = '⠋⠙⠹⠸⠼⠴⠦⠧⠇⠏'
SPINNER_ASCII = '|/-\\'
SPINNER_FPS = 12
COMMIT_BATCH = 1000
DIFF_CACHE_SIZE = 64
HSCROLL_STEP = 8
WHEEL_STEP = 3

UP_KEYS = (curses.KEY_UP, ord('k'))
DOWN_KEYS = (curses.KEY_DOWN, ord('j'))
PGUP_KEYS = (curses.KEY_PPAGE, ord('b'), 2, 21)
PGDN_KEYS = (curses.KEY_NPAGE, ord(' '), 6, 4)
HOME_KEYS = (curses.KEY_HOME, ord('g'))
END_KEYS = (curses.KEY_END, ord('G'))
LEFT_KEYS = (curses.KEY_LEFT, ord('h'))
RIGHT_KEYS = (curses.KEY_RIGHT, ord('l'))
ENTER_KEYS = (10, 13, curses.KEY_ENTER)
BACK_KEYS = (27, 127, 8, curses.KEY_BACKSPACE)

WHEEL_UP = curses.BUTTON4_PRESSED
WHEEL_DOWN = getattr(curses, 'BUTTON5_PRESSED', curses.BUTTON4_PRESSED << 5)
CLICK = curses.BUTTON1_PRESSED | curses.BUTTON1_CLICKED | curses.BUTTON1_DOUBLE_CLICKED

PR_SET_NAME = 15

LIGHT_FG = 15
DARK_LUMINANCE = 40

MOUSE_DRAG_ON = '\x1b[?1002h'
MOUSE_DRAG_OFF = '\x1b[?1002l'

A_ITALIC = getattr(curses, 'A_ITALIC', 0)

STATUS_STYLE = {
    'A': curses.COLOR_GREEN,
    'D': curses.COLOR_RED,
    'M': curses.COLOR_YELLOW,
    'R': curses.COLOR_CYAN,
    'C': curses.COLOR_CYAN,
    'T': curses.COLOR_BLUE,
    'U': curses.COLOR_RED,
    '?': curses.COLOR_MAGENTA,
}

STAGEABLE = ('unstaged', 'untracked', 'staged', 'amend')
STAGED_KINDS = ('staged', 'amend')

KIND_LABEL = {'staged': 'staged', 'amend': 'staged + HEAD', 'unstaged': 'unstaged', 'untracked': 'untracked'}

EXTEND_UP_KEYS = (curses.KEY_SR, ord('K'))
EXTEND_KEYS = EXTEND_UP_KEYS + (curses.KEY_SF, ord('J'))

HELP_LINES = [
    'Keyboard',
    '  Tab / Shift-Tab     Next / previous pane',
    '  Up Down  j k        Move selection, or scroll the diff',
    '  PgUp PgDn  b Space  Half a page up / down (also Ctrl-U Ctrl-D)',
    '  Home End  g G       First / last',
    '  Left Right  h l     Scroll the diff horizontally',
    '  Enter               Go to the next pane',
    '  Esc / Backspace     Go to the previous pane',
    '  n p                 Next / previous hunk (diff)',
    '  r                   Refresh',
    '  e                   Open the selected file in the Git editor',
    '  m                   Run git mergetool on the selected unmerged file',
    '  Q                   Quit',
    '',
    'Staging (Uncommitted changes)',
    '  s / u               Stage / unstage the selected files, or the',
    '                      selected lines when the diff pane is focused',
    '  D                   Discard the selected unstaged files, or the selected',
    '                      unstaged lines when the diff pane is focused',
    '                      (asks to confirm)',
    '  v                   Start / stop selecting a range of files or lines',
    '  Shift-Up Shift-Down Extend the selection (also K J)',
    '  Esc                 Clear the selection',
    '  C                   Commit the staged changes (amends in amend mode);',
    '                      Ctrl-S commits, Enter adds a line, Esc cancels',
    '  a                   Toggle amend mode: Staged also shows the HEAD',
    '                      commit\'s changes, previewing an amended commit;',
    '                      u then removes changes from that preview',
    '                      With only a hunk header (@@) selected,',
    '                      s / u apply to the whole hunk',
    '',
    'Mouse',
    '  Click               Focus a pane and select an item',
    '  Drag                Select a range of files or diff lines',
    '  Wheel               Scroll the pane under the pointer',
    '',
    'File status',
    '  A added  D deleted  M modified  R renamed  C copied',
    '  T type changed  U unmerged  ? untracked',
]

ASCII_FALLBACK = str.maketrans({'→': '>', '←': '<', '↑': '^', '↓': 'v', '●': '*', '·': '|', '…': '...'})

SGR_RE = re.compile(r'\x1b\[([0-9;:?]*)([@-~])')

EMPTY_OBJECTS = {
    'sha1': ('4b825dc642cb6eb9a060e54bf8d69288fbee4904', 'e69de29bb2d1d6434b8b29ae775ad8c2e48c5391'),
    'sha256': ('6ef19b41225c5369f1c104d45d8d85efa9b057b53b14b4b9b939dd74decc5321',
               '473a0f4c3be8a93681a267e3b1e9a7dcda1185436fe141f7749120a303721813'),
}

FileEntry = namedtuple('FileEntry', 'status path old kind')
Commit = namedtuple('Commit', 'rev line')
UNCOMMITTED = Commit(None, None)


class GitError(Exception):
    pass


def page_step(height):
    return max(1, height // 2)


def display(s):
    return s.encode('utf-8', 'surrogateescape').decode('utf-8', 'replace')


def char_width(ch):
    if ord(ch) < 0x300:
        return 1
    if unicodedata.combining(ch):
        return 0
    return 2 if unicodedata.east_asian_width(ch) in 'WF' else 1


def sanitize(s, col=0):
    if s.isascii() and s.isprintable():
        return s, col + len(s)
    out = []
    for ch in s:
        if ch == '\t':
            n = 8 - col % 8
            out.append(' ' * n)
            col += n
        elif ch < ' ' or ch == '\x7f':
            out.append('^' + chr(ord(ch) ^ 0x40))
            col += 2
        elif unicodedata.category(ch) in ('Cc', 'Cs'):
            out.append('?')
            col += 1
        else:
            out.append(ch)
            col += char_width(ch)
    return ''.join(out), col


def seg(text, fg=-1, attr=0, bg=-1):
    text, width = sanitize(display(text))
    return (text, width, fg, bg, attr)


def slice_cols(text, start, limit):
    if text.isascii():
        piece = text[start:start + limit]
        return piece, len(piece)
    out = []
    col = used = 0
    for ch in text:
        w = char_width(ch)
        if col < start:
            if col + w > start:
                pad = min(col + w - start, limit - used)
                out.append(' ' * pad)
                used += pad
            col += w
            continue
        if used + w > limit:
            break
        out.append(ch)
        used += w
        col += w
    return ''.join(out), used


def xterm_rgb(c):
    if c < 16:
        base = [(0, 0, 0), (205, 0, 0), (0, 205, 0), (205, 205, 0),
                (0, 0, 238), (205, 0, 205), (0, 205, 205), (229, 229, 229)]
        r, g, b = base[c % 8]
        return (min(255, r + 50), min(255, g + 50), min(255, b + 50)) if c >= 8 else (r, g, b)
    if c < 232:
        c -= 16
        levels = (0, 95, 135, 175, 215, 255)
        return levels[c // 36], levels[(c // 6) % 6], levels[c % 6]
    v = 8 + 10 * (c - 232)
    return v, v, v


def readable_fg(fg):
    if fg < 0:
        return LIGHT_FG
    r, g, b = xterm_rgb(fg)
    return LIGHT_FG if 0.2126 * r + 0.7152 * g + 0.0722 * b < DARK_LUMINANCE else fg


def rgb_to_256(r, g, b):
    def q(v):
        return 0 if v < 48 else 1 if v < 115 else (v - 35) // 40
    return 16 + 36 * q(r) + 6 * q(g) + q(b)


def rgb_to_8(r, g, b):
    return (r > 127) | ((g > 127) << 1) | ((b > 127) << 2)


def apply_sgr(fg, bg, attr, params):
    codes = [int(p) if p.isdigit() else 0 for p in params.replace(':', ';').split(';')] if params else [0]
    i = 0
    while i < len(codes):
        c = codes[i]
        if c == 0:
            fg, bg, attr = -1, -1, 0
        elif c == 1:
            attr |= curses.A_BOLD
        elif c == 2:
            attr |= curses.A_DIM
        elif c == 3:
            attr |= A_ITALIC
        elif c == 4:
            attr |= curses.A_UNDERLINE
        elif c == 5:
            attr |= curses.A_BLINK
        elif c == 7:
            attr |= curses.A_REVERSE
        elif c == 22:
            attr &= ~(curses.A_BOLD | curses.A_DIM)
        elif c == 23:
            attr &= ~A_ITALIC
        elif c == 24:
            attr &= ~curses.A_UNDERLINE
        elif c == 25:
            attr &= ~curses.A_BLINK
        elif c == 27:
            attr &= ~curses.A_REVERSE
        elif 30 <= c <= 37:
            fg = c - 30
        elif c == 39:
            fg = -1
        elif 40 <= c <= 47:
            bg = c - 40
        elif c == 49:
            bg = -1
        elif 90 <= c <= 97:
            fg = c - 82
        elif 100 <= c <= 107:
            bg = c - 92
        elif c in (38, 48) and i + 1 < len(codes):
            color = None
            if codes[i + 1] == 5 and i + 2 < len(codes):
                color = codes[i + 2] & 0xff
                i += 2
            elif codes[i + 1] == 2 and i + 4 < len(codes):
                color = rgb_to_256(*(min(255, v) for v in codes[i + 2:i + 5]))
                i += 4
            if color is not None:
                if c == 38:
                    fg = color
                else:
                    bg = color
        i += 1
    return fg, bg, attr


def parse_ansi(line):
    segs = []
    fg = bg = -1
    attr = col = pos = 0
    for m in SGR_RE.finditer(line):
        if m.start() > pos:
            text, ncol = sanitize(line[pos:m.start()], col)
            segs.append((text, ncol - col, fg, bg, attr))
            col = ncol
        if m.group(2) == 'm':
            fg, bg, attr = apply_sgr(fg, bg, attr, m.group(1))
        pos = m.end()
    if pos < len(line):
        text, ncol = sanitize(line[pos:], col)
        segs.append((text, ncol - col, fg, bg, attr))
    return segs


def split_lines(text):
    lines = text.split('\n')
    if lines and lines[-1] == '':
        lines.pop()
    return lines


INDEX_RE = re.compile(r'^index ([0-9a-f]+)\.\.([0-9a-f]+)')


def is_empty_file(lines, empty_blob):
    for line in lines:
        plain = SGR_RE.sub('', line)
        m = INDEX_RE.match(plain)
        if m:
            old, new = m.groups()
            blob = old if new.strip('0') == '' else new
            return empty_blob.startswith(blob)
        if plain.startswith('@@'):
            return False
    return None


HUNK_RE = re.compile(r'^@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@(.*)$')


def diff_structure(raw):
    kinds = []
    hunk = -1
    in_hunk = False
    for line in raw:
        if line.startswith('@@'):
            hunk += 1
            in_hunk = True
            kinds.append(('@', hunk))
        elif in_hunk and line[:1] in ('+', '-', ' ', '\\', ''):
            kinds.append((line[:1] or ' ', hunk))
        else:
            in_hunk = False
            kinds.append(('h', -1))
    return kinds


def selected_changes(raw, lo, hi):
    kinds = diff_structure(raw)
    hunk = kinds[lo][1] if lo == hi and kinds[lo][0] == '@' else None
    return {i for i, (k, h) in enumerate(kinds)
            if k in '+-' and (lo <= i <= hi or h == hunk)}


def retarget(token, prefix):
    if token.startswith('"'):
        return '"' + prefix + token[3:]
    return prefix + token[2:]


def filter_block(block, selected, reverse):
    """Keep the selected lines of a run of -/+ lines, turning the rest into context or dropping them.

    Lines that stay on both sides keep their order; the selected lines of the opposite sign are
    placed next to the selected lines of the kept sign, so a selected replacement stays in place.
    """
    kept_sign, other_sign = ('+', '-') if reverse else ('-', '+')
    kept = [(kept_sign if unit[0] in selected else ' ', unit) for unit in block if unit[2] == kept_sign]
    other = [(other_sign, unit) for unit in block if unit[2] == other_sign and unit[0] in selected]
    chosen = [n for n, (op, _) in enumerate(kept) if op != ' ']
    if reverse:
        pos = chosen[0] if chosen else 0
    else:
        pos = chosen[-1] + 1 if chosen else len(kept)
    return kept[:pos] + other + kept[pos:]


def build_patch(raw, selected, reverse):
    """Patch containing only the selected +/- lines of a single-file diff.

    The patch is meant for `git apply --cached`, with `--reverse` when `reverse` is set
    (i.e. when `raw` is a staged diff whose selected lines should be unstaged).
    Returns (patch, zero_context) or None when nothing applicable is selected.
    """
    kinds = diff_structure(raw)
    first = next((i for i, (k, _) in enumerate(kinds) if k == '@'), None)
    if first is None:
        return None
    old_tok = new_tok = new_mode = deleted_mode = None
    for line in raw[:first]:
        if line.startswith('diff --cc') or line.startswith('diff --combined'):
            return None
        if line.startswith('--- '):
            old_tok = line[4:].rstrip('\t')
        elif line.startswith('+++ '):
            new_tok = line[4:].rstrip('\t')
        elif line.startswith('new file mode '):
            new_mode = line
        elif line.startswith('deleted file mode '):
            deleted_mode = line
    if old_tok is None or new_tok is None:
        return None

    hunks = []
    for i, (kind, hunk) in enumerate(kinds):
        if kind == '@':
            hunks.append((raw[i], []))
        elif hunk >= 0:
            hunks[hunk][1].append((i, raw[i], kind))
    all_minus = all(i in selected for _, body in hunks for i, _, k in body if k == '-')
    all_plus = all(i in selected for _, body in hunks for i, _, k in body if k == '+')

    out = []
    offset = 0
    zero_context = False
    for header, body in hunks:
        m = HUNK_RE.match(header)
        if not m:
            return None
        old_start, new_start = int(m.group(1)), int(m.group(3))
        old_count = int(m.group(2)) if m.group(2) is not None else 1
        new_count = int(m.group(4)) if m.group(4) is not None else 1
        units = []
        for i, line, kind in body:
            if kind == '\\':
                if units:
                    units[-1][3].append(line)
            else:
                units.append((i, line, kind, []))
        lines = []
        old_n = new_n = context = 0
        changed = False
        block = []
        for unit in units + [None]:
            if unit is not None and unit[2] in '+-':
                block.append(unit)
                continue
            for op, (i, line, kind, markers) in filter_block(block, selected, reverse):
                changed = changed or op != ' '
                lines.append(op + line[1:])
                lines.extend(markers)
                old_n += op != '+'
                new_n += op != '-'
                context += op == ' '
            block = []
            if unit is not None:
                lines.append(' ' + unit[1][1:])
                lines.extend(unit[3])
                old_n += 1
                new_n += 1
                context += 1
        if not changed:
            continue
        zero_context = zero_context or context == 0
        if reverse:
            eff_new = new_start + (new_count == 0)
            eff_old = eff_new - offset
        else:
            eff_old = old_start + (old_count == 0)
            eff_new = eff_old + offset
        out.append('@@ -%d,%d +%d,%d @@%s' % (eff_old - (old_n == 0), old_n,
                                              eff_new - (new_n == 0), new_n, m.group(5)))
        out.extend(lines)
        offset += new_n - old_n
    if not out:
        return None

    base = (new_tok if new_tok != '/dev/null' else old_tok) if reverse else \
        (old_tok if old_tok != '/dev/null' else new_tok)
    a, b = retarget(base, 'a/'), retarget(base, 'b/')
    tab = '\t' if ' ' in base else ''
    header = ['diff --git %s %s' % (a, b)]
    if new_mode and (not reverse or all_plus):
        header += [new_mode, '--- /dev/null', '+++ ' + b + tab]
    elif deleted_mode and (reverse or all_minus):
        header += [deleted_mode, '--- ' + a + tab, '+++ /dev/null']
    else:
        header += ['--- ' + a + tab, '+++ ' + b + tab]
    return '\n'.join(header + out) + '\n', zero_context


def same_structure(lines, raw):
    if len(lines) != len(raw):
        return False
    for line, (kind, _) in zip(lines, diff_structure(raw)):
        if kind in '@+-' and SGR_RE.sub('', line)[:1] != kind:
            return False
    return True


def entry_paths(entries):
    return [p for e in entries for p in (e.old, e.path) if p]


def parse_name_status(data, kind):
    tokens = data.split(b'\0')
    entries = []
    i = 0
    while i < len(tokens) and tokens[i]:
        status = tokens[i].decode('ascii', 'replace')
        letter = status[:1]
        if letter in ('R', 'C') and i + 2 < len(tokens):
            old = os.fsdecode(tokens[i + 1])
            new = os.fsdecode(tokens[i + 2])
            entries.append(FileEntry(letter, new, old, kind))
            i += 3
        elif i + 1 < len(tokens):
            entries.append(FileEntry(letter, os.fsdecode(tokens[i + 1]), None, kind))
            i += 2
        else:
            break
    return entries


class Repo:
    def __init__(self, ref=None):
        self.ref = ref
        self.env = dict(os.environ, GIT_OPTIONAL_LOCKS='0', GIT_LITERAL_PATHSPECS='1', GIT_PAGER='cat', PAGER='cat')
        self.root = '.'
        root, object_format = self.run('rev-parse', '--show-toplevel', '--show-object-format').split(b'\n')[:2]
        self.root = os.fsdecode(root)
        self.empty_tree, self.empty_blob = EMPTY_OBJECTS.get(object_format.decode(), EMPTY_OBJECTS['sha1'])
        self.parents = {}

    def run(self, *args, ok=(0,), input=None):
        proc = subprocess.run(
            ['git', '-c', 'core.quotePath=false'] + list(args),
            cwd=self.root, env=self.env, input=input,
            stdin=None if input is not None else subprocess.DEVNULL,
            stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        if proc.returncode not in ok:
            err = (proc.stderr or proc.stdout).decode('utf-8', 'replace').strip()
            raise GitError(err or 'git %s failed with exit code %d' % (args[0], proc.returncode))
        return proc.stdout

    def head(self):
        out = self.run('rev-parse', '-q', '--verify', 'HEAD^{commit}', ok=(0, 1, 128)).strip()
        return out.decode() or None

    def branch(self):
        name = self.run('symbolic-ref', '--short', '-q', 'HEAD', ok=(0, 1)).decode('utf-8', 'replace').strip()
        if name:
            return name
        head = self.head()
        return 'detached at %s' % head[:10] if head else 'detached HEAD'

    def resolve(self, ref):
        return self.run('rev-parse', '-q', '--verify', '--end-of-options', ref + '^{commit}',
                        ok=(0, 1, 128)).strip().decode() or None

    def state(self):
        if self.ref is None:
            return self.head(), self.branch()
        rev = self.resolve(self.ref)
        if rev is None:
            raise GitError('%s: not a valid branch or commit' % self.ref)
        return rev, self.ref

    def commits(self, limit, head):
        if head is None:
            return []
        common = ['--no-show-signature', '-n', str(limit), head, '--']
        lines = split_lines(self.run('log', '--oneline', '--decorate', '--color=always', *common)
                            .decode('utf-8', 'replace'))
        revs = self.run('log', '--format=%H', *common).decode().split()
        return [Commit(r, l) for r, l in zip(revs, lines)]

    def parent(self, rev):
        if rev not in self.parents:
            out = self.run('rev-parse', '-q', '--verify', rev + '^1', ok=(0, 1, 128)).strip()
            self.parents[rev] = out.decode() or self.empty_tree
        return self.parents[rev]

    def commit_files(self, rev):
        out = self.run('diff', '--name-status', '-z', '-M', self.parent(rev), rev)
        return parse_name_status(out, 'commit')

    def amend_base(self):
        head = self.head()
        if head is None:
            raise GitError('There is no commit to amend')
        return self.parent(head)

    def status(self, amend=False, paths=None):
        untracked = 'all' if paths is None else 'no'
        out = self.run('status', '--porcelain=v1', '-z', '--untracked-files=' + untracked, '--find-renames')
        tokens = out.split(b'\0')
        unstaged, staged = [], []
        i = 0
        while i < len(tokens):
            token = tokens[i]
            i += 1
            if len(token) < 4:
                continue
            x, y, path = chr(token[0]), chr(token[1]), os.fsdecode(token[3:])
            old = None
            if (x in 'RC' or y in 'RC') and i < len(tokens):
                old = os.fsdecode(tokens[i])
                i += 1
            if x == '!':
                continue
            if x == '?':
                unstaged.append(FileEntry('?', path, None, 'untracked'))
            elif 'U' in (x, y) or (x == y and x in 'AD'):
                unstaged.append(FileEntry('U', path, None, 'unstaged'))
            else:
                if x != ' ':
                    staged.append(FileEntry(x, path, old if x in 'RC' else None, 'staged'))
                if y != ' ':
                    unstaged.append(FileEntry(y, path, old if y in 'RC' else None, 'unstaged'))
        if paths:
            out = self.run('ls-files', '--others', '--exclude-standard', '-z', '--', *paths)
            unstaged += [FileEntry('?', os.fsdecode(p), None, 'untracked') for p in out.split(b'\0') if p]
        unstaged.sort(key=lambda e: e.path)
        if amend:
            out = self.run('diff', '--cached', '--name-status', '-z', '-M', self.amend_base())
            staged = [e for e in parse_name_status(out, 'amend') if e.status != 'U']
        return unstaged, staged, amend, paths

    def is_empty(self, entry, rev):
        if entry.kind in ('unstaged', 'untracked'):
            path = os.path.join(self.root, entry.path)
            return os.path.isfile(path) and os.path.getsize(path) == 0
        spec = ('%s:%s' % (rev, entry.path)) if entry.kind == 'commit' else ':' + entry.path
        out = self.run('cat-file', '-s', spec, ok=(0, 128)).strip()
        return out == b'0'

    def diff(self, entry, rev, color=True):
        base = ['diff', '--no-ext-diff']
        if color:
            base.append('--color=always')
        else:
            base += ['--no-color', '--no-textconv', '--src-prefix=a/', '--dst-prefix=b/']
        paths = [entry.old, entry.path] if entry.old else [entry.path]
        if entry.kind == 'commit':
            return self.run(*base, '-M', self.parent(rev), rev, '--', *paths)
        if entry.kind == 'staged':
            return self.run(*base, '--cached', '-M', '--', *paths)
        if entry.kind == 'amend':
            return self.run(*base, '--cached', '-M', self.amend_base(), '--', *paths)
        if entry.kind == 'untracked':
            return self.run(*base, '--no-index', '--', '/dev/null', entry.path, ok=(0, 1))
        return self.run(*base, '-M', '--', *paths)

    def diff_lines(self, entry, rev):
        """Colored diff lines for display, plus the matching raw lines when the diff can be staged."""
        try:
            lines = split_lines(self.diff(entry, rev).decode('utf-8', 'replace'))
            raw = None
            if entry.kind in STAGEABLE and entry.status != 'U':
                raw = split_lines(self.diff(entry, rev, color=False).decode('utf-8', 'surrogateescape'))
        except (GitError, OSError) as e:
            return ['\x1b[31m' + line for line in str(e).splitlines()], None
        empty = is_empty_file(lines, self.empty_blob)
        if empty is None and entry.status != 'D':
            empty = self.is_empty(entry, rev)
        if empty:
            lines.append('\x1b[2;3m(empty file)\x1b[0m')
            if raw is not None:
                raw.append('~')
        if raw is not None and not same_structure(lines, raw):
            raw = None
        return lines, raw

    def stage_files(self, entries):
        paths = entry_paths(entries)
        self.run('add', '-A', '--', *paths)

    def unstage_files(self, entries):
        paths = entry_paths(entries)
        base = self.amend_base() if any(e.kind == 'amend' for e in entries) else self.head()
        if base and base != self.empty_tree:
            self.run('reset', '-q', base, '--', *paths, ok=(0, 1))
        else:
            self.run('rm', '-r', '-q', '-f', '--cached', '--ignore-unmatch', '--', *paths)

    def discard_files(self, entries):
        paths = [p for e in entries if e.kind != 'untracked' for p in (e.old, e.path) if p]
        untracked = [e.path for e in entries if e.kind == 'untracked']
        if paths:
            self.run('restore', '--worktree', '--', *paths)
        if untracked:
            self.run('clean', '-f', '-q', '--', *untracked)

    def discard_patch(self, patch, zero_context):
        args = ['apply', '--reverse', '--whitespace=nowarn'] + (['--unidiff-zero'] if zero_context else [])
        self.run(*args, '-', input=patch.encode('utf-8', 'surrogateescape'))

    def editor(self):
        return self.run('var', 'GIT_EDITOR').decode('utf-8', 'replace').strip()

    def message(self, rev='HEAD'):
        return self.run('log', '-1', '--format=%B', rev, '--').decode('utf-8', 'replace').rstrip()

    def commit(self, message, amend):
        args = ['commit', '-q', '--cleanup=whitespace', '-F', '-']
        if amend:
            args.insert(1, '--amend')
        self.run(*args, input=message.encode('utf-8'))
        return self.run('log', '-1', '--format=%h %s', '--').decode('utf-8', 'replace').strip()

    def apply_patch(self, patch, reverse, zero_context):
        args = ['apply', '--cached', '--whitespace=nowarn']
        if reverse:
            args.append('--reverse')
        if zero_context:
            args.append('--unidiff-zero')
        self.run(*args, '-', input=patch.encode('utf-8', 'surrogateescape'))


class Job:
    """Runs work in a background thread; a new submission replaces any not yet started."""

    def __init__(self, results):
        self.results = results
        self.lock = threading.Lock()
        self.pending = None
        self.busy = False

    def submit(self, work, done):
        with self.lock:
            self.pending = (work, done)
            if not self.busy:
                self.busy = True
                threading.Thread(target=self._run, daemon=True).start()

    def _run(self):
        while True:
            with self.lock:
                if self.pending is None:
                    self.busy = False
                    return
                work, done = self.pending
                self.pending = None
            try:
                result = work()
            except Exception as e:
                result = e
            self.results.put((done, result))


class ListView:
    def __init__(self):
        self.items = []
        self.sel = 0
        self.top = 0
        self.anchor = None

    def current(self):
        return self.items[self.sel] if 0 <= self.sel < len(self.items) else None

    def selection(self):
        start = self.sel if self.anchor is None else self.anchor
        return min(start, self.sel), max(start, self.sel)

    def selected(self):
        lo, hi = self.selection()
        return self.items[lo:hi + 1]

    def set(self, items, key=None):
        old = self.current()
        old_anchor = self.items[self.anchor] if self.anchor is not None and self.anchor < len(self.items) else None
        self.items = items
        self.anchor = None
        if key is None or old is None:
            self.sel = self.top = 0
            return False
        if old_anchor is not None:
            self.anchor = next((i for i, item in enumerate(items) if key(item) == key(old_anchor)), None)
        wanted = key(old)
        for i, item in enumerate(items):
            if key(item) == wanted:
                self.sel = i
                return True
        self.sel = max(0, min(self.sel, len(items) - 1))
        return False

    def select(self, index, height, extend=False):
        if not self.items:
            return False
        if extend and self.anchor is None:
            self.anchor = self.sel
        index = max(0, min(index, len(self.items) - 1))
        changed = index != self.sel
        self.sel = index
        if self.sel < self.top:
            self.top = self.sel
        elif self.sel >= self.top + height:
            self.top = self.sel - height + 1
        return changed

    def scroll(self, delta, height):
        self.top = max(0, min(self.top + delta, len(self.items) - height))


class DiffView:
    def __init__(self):
        self.lines = []
        self.raw = None
        self.gen = -1
        self.cache = {}
        self.top = 0
        self.left = 0
        self.width = 0
        self.title = ''
        self.cursor = 0
        self.anchor = None

    def set(self, lines, title, keep=False, raw=None, gen=-1):
        self.title = title
        self.raw = raw
        self.gen = gen
        if keep and lines == self.lines:
            return
        self.lines = lines
        self.cache = {}
        self.width = max(map(len, lines), default=0)
        self.anchor = None
        if keep:
            self.cursor = max(0, min(self.cursor, len(lines) - 1))
        else:
            self.top = self.left = 0
            self.cursor = self.hunk_lines()[0] if self.hunk_lines() else 0

    def hunk_lines(self):
        if self.raw is None:
            return [i for i, line in enumerate(self.lines) if SGR_RE.sub('', line).startswith('@@')]
        return [i for i, (kind, _) in enumerate(diff_structure(self.raw)) if kind == '@']

    def selection(self):
        start = self.cursor if self.anchor is None else self.anchor
        return min(start, self.cursor), max(start, self.cursor)

    def move_cursor(self, delta, height, extend=False):
        if not self.lines:
            return
        if extend and self.anchor is None:
            self.anchor = self.cursor
        self.cursor = max(0, min(self.cursor + delta, len(self.lines) - 1))
        if self.cursor < self.top:
            self.top = self.cursor
        elif self.cursor >= self.top + height:
            self.top = self.cursor - height + 1

    def parsed(self, i):
        segs = self.cache.get(i)
        if segs is None:
            segs = self.cache[i] = parse_ansi(self.lines[i])
        return segs

    def scroll(self, delta, height):
        self.top = max(0, min(self.top + delta, len(self.lines) - height))

    def hscroll(self, delta, width):
        self.left = max(0, min(self.left + delta, self.width - width))


def text_width(text):
    return sum(char_width(ch) for ch in text)


class TextEditor:
    def __init__(self, text=''):
        self.lines = text.split('\n')
        self.row = len(self.lines) - 1
        self.col = len(self.lines[-1])
        self.top = 0
        self.left = 0

    @property
    def text(self):
        return '\n'.join(self.lines)

    def insert(self, text):
        for i, part in enumerate(text.replace('\r\n', '\n').replace('\r', '\n').split('\n')):
            if i:
                self.newline()
            part = ''.join(ch for ch in part.replace('\t', '    ') if ch.isprintable())
            line = self.lines[self.row]
            self.lines[self.row] = line[:self.col] + part + line[self.col:]
            self.col += len(part)

    def newline(self):
        line = self.lines[self.row]
        self.lines[self.row:self.row + 1] = [line[:self.col], line[self.col:]]
        self.row += 1
        self.col = 0

    def backspace(self):
        if self.col:
            line = self.lines[self.row]
            self.lines[self.row] = line[:self.col - 1] + line[self.col:]
            self.col -= 1
        elif self.row:
            self.col = len(self.lines[self.row - 1])
            self.lines[self.row - 1:self.row + 1] = [self.lines[self.row - 1] + self.lines[self.row]]
            self.row -= 1

    def delete(self):
        line = self.lines[self.row]
        if self.col < len(line):
            self.lines[self.row] = line[:self.col] + line[self.col + 1:]
        elif self.row < len(self.lines) - 1:
            self.lines[self.row:self.row + 2] = [line + self.lines[self.row + 1]]

    def move(self, drow=0, dcol=0):
        if dcol:
            self.col += dcol
            if self.col < 0 and self.row:
                self.row -= 1
                self.col = len(self.lines[self.row])
            elif self.col > len(self.lines[self.row]) and self.row < len(self.lines) - 1:
                self.row += 1
                self.col = 0
        if drow:
            self.row = max(0, min(self.row + drow, len(self.lines) - 1))
        self.col = max(0, min(self.col, len(self.lines[self.row])))

    def key(self, ch, height):
        if isinstance(ch, str):
            self.insert(ch)
        elif ch in ENTER_KEYS:
            self.newline()
        elif ch in (curses.KEY_BACKSPACE, 127, 8):
            self.backspace()
        elif ch in (curses.KEY_DC, 4):
            self.delete()
        elif ch in (curses.KEY_LEFT, 2):
            self.move(dcol=-1)
        elif ch in (curses.KEY_RIGHT, 6):
            self.move(dcol=1)
        elif ch in (curses.KEY_UP, 16):
            self.move(drow=-1)
        elif ch in (curses.KEY_DOWN, 14):
            self.move(drow=1)
        elif ch == curses.KEY_PPAGE:
            self.move(drow=-height)
        elif ch == curses.KEY_NPAGE:
            self.move(drow=height)
        elif ch in (curses.KEY_HOME, 1):
            self.col = 0
        elif ch in (curses.KEY_END, 5):
            self.col = len(self.lines[self.row])
        elif ch == 11:
            self.lines[self.row] = self.lines[self.row][:self.col]
        elif ch == 21:
            self.lines[self.row] = self.lines[self.row][self.col:]
            self.col = 0

    def scroll_into_view(self, height, width):
        self.top = max(min(self.top, self.row), self.row - height + 1)
        x = text_width(self.lines[self.row][:self.col])
        self.left = max(min(self.left, x), x - width + 1)
        return self.row - self.top, x - self.left


class Confirm:
    def __init__(self, title, text, work, message, paths, check=None):
        self.title = title
        self.text = text
        self.work = work
        self.message = message
        self.paths = paths
        self.check = check


class CommitDialog:
    def __init__(self, amend, text, files):
        self.amend = amend
        self.editor = TextEditor(text)
        self.files = files
        self.busy = False
        self.error = ''


class App:
    def __init__(self, scr, repo):
        self.scr = scr
        self.repo = repo
        self.commits = ListView()
        self.files = ListView()
        self.unstaged = ListView()
        self.staged = ListView()
        self.views = {'commits': self.commits, 'files': self.files,
                      'unstaged': self.unstaged, 'staged': self.staged}
        self.diff = DiffView()
        self.branch_mode = repo.ref is not None
        self.focus = 'commits' if self.branch_mode else 'unstaged'
        self.active = 'files' if self.branch_mode else 'unstaged'
        self.rects = {}
        self.commit_limit = COMMIT_BATCH
        self.more_commits = False
        self.head_state = (None, '')
        self.diff_cache = OrderedDict()
        self.message = ''
        self.message_error = False
        self.message_time = 0.0
        self.show_help = False
        self.encoding = locale.getpreferredencoding(False)
        self.utf8 = self.encoding.lower().replace('-', '') == 'utf8'
        self.border_chars = '─│┌┐└┘' if self.utf8 else '-|++++'
        self.files_cache = OrderedDict()
        self.status_loaded = False
        self.diff_target = None
        self.results = queue.Queue()
        self.jobs = {name: Job(self.results) for name in ('commits', 'files', 'status', 'quick_status', 'diff', 'state', 'action')}
        self.action_gen = 0
        self.action_running = False
        self.status_req = self.status_shown = self.status_need = self.status_applied = 0
        self.diff_req = self.diff_shown = self.diff_need = 0
        self.commits_req = self.commits_shown = self.commits_need = 0
        self.amend = False
        self.dragging = None
        self.dialog = None
        self.confirm = None
        self.drafts = {}
        self.cursor_visible = False
        self.last_activity = time.monotonic()
        self.init_colors()
        if self.branch_mode:
            self.head_state = repo.state()
            commits = repo.commits(self.commit_limit, self.head_state[0])
            self.more_commits = len(commits) >= self.commit_limit
            self.commits.set(commits)
        else:
            self.commits.set([UNCOMMITTED])
            self.request_commits()
        self.on_commit_changed()

    # ----- colors -----

    def init_colors(self):
        self.attr_cache = {}
        self.pairs = {}
        self.colors = 0
        self.default_colors = False
        if not curses.has_colors():
            return
        curses.start_color()
        try:
            curses.use_default_colors()
            self.default_colors = True
        except curses.error:
            pass
        self.colors = curses.COLORS
        self.max_pairs = min(curses.COLOR_PAIRS, 256)

    def map_color(self, c, is_fg):
        if c < 0 or c < self.colors:
            return c, 0
        if c < 16:
            return c - 8, curses.A_BOLD if is_fg else 0
        rgb = xterm_rgb(c)
        if self.colors >= 256:
            return rgb_to_256(*rgb), 0
        return rgb_to_8(*rgb), 0

    def attr(self, fg=-1, bg=-1, flags=0):
        key = (fg, bg, flags)
        cached = self.attr_cache.get(key)
        if cached is not None:
            return cached
        if not self.colors:
            result = flags | (curses.A_REVERSE if bg >= 0 else 0)
        else:
            fgm, extra = self.map_color(fg, True)
            bgm, _ = self.map_color(bg, False)
            if not self.default_colors:
                fgm = curses.COLOR_WHITE if fgm < 0 else fgm
                bgm = curses.COLOR_BLACK if bgm < 0 else bgm
            pair = 0
            if fgm >= 0 or bgm >= 0:
                pair = self.pairs.get((fgm, bgm))
                if pair is None:
                    pair = len(self.pairs) + 1
                    if pair < self.max_pairs:
                        curses.init_pair(pair, fgm, bgm)
                        self.pairs[(fgm, bgm)] = pair
                    else:
                        pair = 0
            result = curses.color_pair(pair) | flags | extra
        self.attr_cache[key] = result
        return result

    def selection_style(self, focused):
        if self.colors >= 256:
            return (24 if focused else 238), 0
        if self.colors >= 8:
            return (curses.COLOR_BLUE, 0) if focused else (-1, curses.A_REVERSE)
        return -1, curses.A_REVERSE if focused else curses.A_UNDERLINE

    # ----- state -----

    @property
    def uncommitted(self):
        current = self.commits.current()
        return current is None or current.rev is None

    def flash(self, text, error=False):
        self.message = ' '.join(text.split())
        self.message_error = error
        self.message_time = time.monotonic()

    def busy(self):
        return any(job.busy for job in self.jobs.values()) or not self.results.empty()

    def lists_loading(self):
        if self.uncommitted:
            return not self.status_loaded
        return self.commits.current().rev not in self.files_cache and self.jobs['files'].busy

    def status_stale(self):
        return self.action_running or self.status_shown < self.status_need

    def diff_is_stale(self):
        return self.diff_shown < self.diff_need or (self.uncommitted and self.status_stale())

    def spinner(self):
        frames = SPINNER_UTF8 if self.utf8 else SPINNER_ASCII
        return frames[int(time.monotonic() * SPINNER_FPS) % len(frames)]

    def drain(self):
        while True:
            try:
                done, result = self.results.get_nowait()
            except queue.Empty:
                return
            self.last_activity = time.monotonic()
            if isinstance(result, Exception) and not isinstance(result, (GitError, OSError)):
                raise result
            done(result)

    def request_commits(self, need=False):
        limit = self.commit_limit
        self.commits_req += 1
        req = self.commits_req
        if need:
            self.commits_need = req

        def work():
            state = self.repo.state()
            return state, self.repo.commits(limit, state[0]), limit
        self.jobs['commits'].submit(work, lambda r: self.apply_commits(req, r))

    def apply_commits(self, req, result):
        self.commits_shown = max(self.commits_shown, req)
        if isinstance(result, Exception):
            self.flash(str(result), True)
            return
        if self.branch_mode and not result[1]:
            return
        self.head_state, commits, limit = result
        self.more_commits = len(commits) >= limit
        found = self.commits.set(commits if self.branch_mode else [UNCOMMITTED] + commits, lambda c: c.rev)
        if not found:
            self.commits.sel = self.commits.top = 0
            self.on_commit_changed()

    def on_commit_changed(self):
        commit = self.commits.current()
        if commit.rev is None:
            self.fix_active()
            if self.focus == 'files':
                self.focus = self.active
            self.request_status()
            self.load_diff()
            return
        self.active = 'files'
        if self.focus in ('unstaged', 'staged'):
            self.focus = 'files'
        files = self.files_cache.get(commit.rev)
        if files is not None:
            self.files.set(files)
            self.load_diff()
            return
        self.files.set([])
        self.load_diff()
        rev = commit.rev
        self.jobs['files'].submit(lambda: self.repo.commit_files(rev), lambda r: self.apply_files(rev, r))

    def apply_files(self, rev, result):
        if isinstance(result, Exception):
            self.flash(str(result), True)
            result = []
        else:
            self.files_cache[rev] = result
            while len(self.files_cache) > DIFF_CACHE_SIZE:
                self.files_cache.popitem(last=False)
        if self.commits.current().rev == rev:
            self.files.set(result)
            self.load_diff()

    def request_status(self, need=False, paths=None):
        amend = self.amend
        self.status_req += 1
        req = self.status_req
        if need:
            self.status_need = req
        job = self.jobs['status' if paths is None else 'quick_status']
        job.submit(lambda: self.repo.status(amend, paths), lambda r: self.apply_status(req, r))

    def unavailable(self, action):
        if self.branch_mode:
            return 'Cannot %s while viewing a branch' % action
        return 'Select "Uncommitted changes" to %s' % action

    def toggle_amend(self):
        if not self.uncommitted:
            self.flash(self.unavailable('toggle amend mode'), True)
            return
        if not self.amend and self.head_state[0] is None:
            self.flash('There is no commit to amend', True)
            return
        self.amend = not self.amend
        self.flash('Amend mode: Staged shows staged changes plus the HEAD commit' if self.amend
                   else 'Amend mode off')
        self.request_status(need=True)

    def apply_status(self, req, result):
        if isinstance(result, Exception):
            self.status_shown = max(self.status_shown, req)
            self.flash(str(result), True)
            return
        unstaged, staged, amend, paths = result
        if amend != self.amend:
            return
        self.status_shown = max(self.status_shown, req)
        if req < self.status_applied:
            return
        self.status_applied = req
        if paths is not None:
            touched = set(paths)
            unstaged = sorted(unstaged + [e for e in self.unstaged.items
                                          if e.kind == 'untracked' and e.path not in touched],
                              key=lambda e: e.path)
        before = self.current_file() if self.uncommitted else None
        key = lambda e: e.path
        self.unstaged.set(unstaged, key)
        self.staged.set(staged, key)
        first = not self.status_loaded
        self.status_loaded = True
        if self.uncommitted:
            self.fix_active()
            if first and self.focus == 'unstaged' and not unstaged and staged:
                self.focus = 'staged'
            after = self.current_file()
            self.load_diff(keep=before is not None and before == after)

    def fix_active(self):
        if self.active not in ('unstaged', 'staged'):
            self.active = 'unstaged' if self.unstaged.items or not self.staged.items else 'staged'
        elif not self.views[self.active].items:
            other = 'staged' if self.active == 'unstaged' else 'unstaged'
            if self.views[other].items:
                self.active = other

    def current_file(self):
        return self.views[self.active].current()

    def load_diff(self, keep=False, need=False):
        entry = self.current_file()
        self.diff_req += 1
        if need:
            self.diff_need = self.diff_req
        if entry is None:
            self.diff_target = None
            self.diff_shown = self.diff_req
            self.diff.set([], '', keep)
            return
        rev = self.commits.current().rev
        key = (rev, entry)
        self.diff_target = key
        title = display(entry.path if not entry.old else '%s → %s' % (entry.old, entry.path))
        if entry.kind in KIND_LABEL:
            title += ' (%s)' % KIND_LABEL[entry.kind]
        cached = self.diff_cache.get(key) if rev else None
        if cached is not None:
            self.diff_cache.move_to_end(key)
            self.diff.set(cached[0], title, keep)
            self.diff_shown = self.diff_req
            return
        if not keep:
            self.diff.set([], title)
        gen = self.action_gen
        req = self.diff_req
        self.jobs['diff'].submit(lambda: self.repo.diff_lines(entry, rev),
                                 lambda r: self.apply_diff(key, title, keep, gen, req, r))

    def apply_diff(self, key, title, keep, gen, req, result):
        if isinstance(result, Exception):
            result = ['\x1b[31m' + line for line in str(result).splitlines()], None
        elif key[0]:
            self.diff_cache[key] = result
            while len(self.diff_cache) > DIFF_CACHE_SIZE:
                self.diff_cache.popitem(last=False)
        if key == self.diff_target:
            self.diff.set(result[0], title, keep, result[1], gen)
        if key == self.diff_target or req == self.diff_req:
            self.diff_shown = max(self.diff_shown, req)

    def stage(self, stage):
        if not self.uncommitted:
            self.flash(self.unavailable('stage or unstage'), True)
        elif self.jobs['action'].busy:
            self.flash('Still applying the previous change', True)
        elif self.focus == 'diff':
            self.stage_lines(stage)
        else:
            self.stage_file(stage)

    def stage_file(self, stage):
        name = self.focus if self.focus in ('unstaged', 'staged') else self.active
        entries = self.views[name].selected()
        if not entries:
            self.flash('No file selected', True)
        elif stage and name != 'unstaged':
            self.flash('Already staged; press u to unstage', True)
        elif not stage and name != 'staged':
            self.flash('Not staged; press s to stage', True)
        else:
            work = self.repo.stage_files if stage else self.repo.unstage_files
            verb = 'Staged' if stage else 'Unstaged'
            what = display(entries[0].path) if len(entries) == 1 else '%d files' % len(entries)
            self.run_action(lambda: work(entries), '%s %s' % (verb, what), entry_paths(entries))

    def stage_lines(self, stage):
        dv = self.diff
        entry = self.current_file()
        if entry is None or dv.raw is None:
            self.flash("Lines of this diff can't be staged", True)
            return
        if stage == (entry.kind in STAGED_KINDS):
            self.flash('Already staged; press u to unstage' if stage else 'Not staged; press s to stage', True)
            return
        if dv.gen != self.action_gen:
            self.flash('Wait for the diff to refresh', True)
            return
        selected = selected_changes(dv.raw, *dv.selection())
        result = build_patch(dv.raw, selected, not stage) if selected else None
        if result is None:
            self.flash('No changed lines selected', True)
            return
        patch, zero_context = result
        verb = 'Staged' if stage else 'Unstaged'
        message = '%s %d line%s' % (verb, len(selected), '' if len(selected) == 1 else 's')
        self.run_action(lambda: self.repo.apply_patch(patch, not stage, zero_context), message,
                        entry_paths([entry]))

    def discard(self):
        if not self.uncommitted:
            self.flash(self.unavailable('discard changes'), True)
        elif self.action_running:
            self.flash('Still applying the previous change', True)
        elif self.focus == 'diff':
            self.discard_lines()
        else:
            self.discard_file()

    def discard_file(self):
        name = self.focus if self.focus in ('unstaged', 'staged') else self.active
        if name == 'staged':
            self.flash('Only unstaged changes can be discarded; press u to unstage', True)
            return
        entries = self.views[name].selected()
        if not entries:
            self.flash('No file selected', True)
            return
        what = display(entries[0].path) if len(entries) == 1 else '%d files' % len(entries)
        if all(e.kind == 'untracked' for e in entries):
            text = 'Delete untracked %s%s?' % ('file ' if len(entries) == 1 else '', what)
        else:
            text = 'Discard the unstaged changes to %s?' % what
            if any(e.kind == 'untracked' for e in entries):
                text += ' Untracked files are deleted.'
        text += " This can't be undone."
        self.confirm = Confirm('Discard', text, lambda: self.repo.discard_files(entries),
                               'Discarded %s' % what, entry_paths(entries))

    def discard_lines(self):
        dv = self.diff
        entry = self.current_file()
        if entry is None or dv.raw is None:
            self.flash("Lines of this diff can't be discarded", True)
            return
        if entry.kind in STAGED_KINDS:
            self.flash('Only unstaged changes can be discarded; press u to unstage', True)
            return
        if dv.gen != self.action_gen:
            self.flash('Wait for the diff to refresh', True)
            return
        selected = selected_changes(dv.raw, *dv.selection())
        result = build_patch(dv.raw, selected, True) if selected else None
        if result is None:
            self.flash('No changed lines selected', True)
            return
        patch, zero_context = result
        raw = list(dv.raw)
        lines = '%d line%s' % (len(selected), '' if len(selected) == 1 else 's')
        text = "Discard %s of %s in the working tree? This can't be undone." % (lines, display(entry.path))

        def check():
            if dv.raw != raw or self.current_file() != entry:
                return 'The diff changed; select the lines again'
            return None
        self.confirm = Confirm('Discard', text, lambda: self.repo.discard_patch(patch, zero_context),
                               'Discarded %s' % lines, entry_paths([entry]), check)

    def confirm_key(self, ch):
        if ch == curses.KEY_MOUSE:
            try:
                curses.getmouse()
            except curses.error:
                pass
            return
        if ch == curses.KEY_RESIZE:
            return
        confirm, self.confirm = self.confirm, None
        if ch not in (ord('y'), ord('Y')):
            self.flash('Cancelled')
            return
        error = confirm.check() if confirm.check else None
        if error:
            self.flash(error, True)
        elif self.action_running:
            self.flash('Still applying the previous change', True)
        else:
            self.run_action(confirm.work, confirm.message, confirm.paths)

    def run_action(self, work, message, paths):
        self.action_running = True
        self.jobs['action'].submit(work, lambda r: self.action_done(message, paths, r))

    def action_done(self, message, paths, result):
        if isinstance(result, Exception):
            self.flash(str(result), True)
        else:
            self.flash(message)
        self.after_change(paths)

    def after_change(self, paths):
        self.action_gen += 1
        self.action_running = False
        self.diff.anchor = self.unstaged.anchor = self.staged.anchor = None
        self.request_status(need=True, paths=paths)
        self.load_diff(keep=True, need=True)

    def draft_key(self):
        return ('amend', self.head_state[0]) if self.amend else 'new'

    def open_commit(self):
        if not self.uncommitted:
            self.flash(self.unavailable('commit'), True)
            return
        if self.action_running:
            self.flash('Still applying the previous change', True)
            return
        if self.status_loaded and not self.amend and not self.staged.items:
            self.flash('Nothing staged to commit', True)
            return
        text = self.drafts.get(self.draft_key())
        if text is None and self.amend:
            try:
                text = self.repo.message()
            except GitError as e:
                self.flash(str(e), True)
                return
        files = len(self.staged.items) if self.status_loaded else None
        self.dialog = CommitDialog(self.amend, text or '', files)

    def submit_commit(self):
        dialog = self.dialog
        message = dialog.editor.text
        if not message.strip():
            dialog.error = 'The commit message is empty'
            return
        dialog.busy = True
        dialog.error = ''
        self.action_running = True
        amend = dialog.amend
        self.jobs['action'].submit(lambda: self.repo.commit(message, amend), lambda r: self.commit_done(amend, r))

    def commit_done(self, amend, result):
        dialog = self.dialog
        if isinstance(result, Exception):
            self.action_running = False
            if dialog is not None:
                dialog.busy = False
                dialog.error = str(result)
            else:
                self.flash(str(result), True)
            return
        self.drafts.pop(self.draft_key(), None)
        self.dialog = None
        if amend:
            self.amend = False
        self.flash('%s %s' % ('Amended' if amend else 'Committed', result))
        self.request_commits(need=True)
        self.after_change([])

    def dialog_key(self, ch):
        dialog = self.dialog
        if ch == curses.KEY_MOUSE:
            try:
                curses.getmouse()
            except curses.error:
                pass
            return
        if dialog.busy or ch == curses.KEY_RESIZE:
            return
        if ch == 27:
            self.drafts[self.draft_key()] = dialog.editor.text
            self.dialog = None
        elif ch == 19:
            self.submit_commit()
        else:
            dialog.error = ''
            dialog.editor.key(ch, self.dialog_rows())

    def edit_file(self):
        entry = self.current_file()
        if entry is None:
            self.flash('No file selected', True)
            return
        path = os.path.join(self.repo.root, entry.path)
        if not os.path.isfile(path):
            self.flash('%s is not in the working tree' % display(entry.path), True)
            return
        try:
            editor = self.repo.editor()
        except (GitError, OSError) as e:
            self.flash(str(e), True)
            return
        self.run_interactive(['sh', '-c', editor + ' "$@"', editor, path], 'Editor')

    def merge_file(self):
        entry = self.current_file()
        if entry is None:
            self.flash('No file selected', True)
            return
        if entry.kind != 'unstaged' or entry.status != 'U':
            self.flash('%s is not unmerged' % display(entry.path), True)
            return
        self.run_interactive(['git', 'mergetool', '--', entry.path], 'Merge tool', env=self.repo.env)

    def run_interactive(self, argv, name, env=None):
        sys.stdout.write(MOUSE_DRAG_OFF)
        sys.stdout.flush()
        curses.def_prog_mode()
        curses.endwin()
        handlers = [(sig, signal.signal(sig, signal.SIG_IGN)) for sig in (signal.SIGINT, signal.SIGQUIT)]
        try:
            code = subprocess.call(argv, cwd=self.repo.root, env=env)
            error = '%s exited with code %d' % (name, code) if code else None
        except OSError as e:
            error = str(e)
        finally:
            for sig, handler in handlers:
                signal.signal(sig, handler)
            curses.reset_prog_mode()
            sys.stdout.write(MOUSE_DRAG_ON)
            sys.stdout.flush()
            curses.flushinp()
            self.scr.clear()
        if error:
            self.flash(error, True)
        self.refresh()

    def refresh(self):
        self.request_commits(need=True)
        if self.uncommitted:
            self.request_status(need=True)
        self.diff_cache.clear()
        self.load_diff(keep=True, need=True)

    def tick(self):
        self.last_activity = time.monotonic()
        self.jobs['state'].submit(self.repo.state, self.apply_state)
        if self.uncommitted:
            self.request_status()

    def apply_state(self, state):
        if not isinstance(state, Exception) and state != self.head_state:
            self.request_commits()

    # ----- layout & drawing -----

    def panes(self):
        if self.uncommitted:
            return ['commits', 'unstaged', 'staged', 'diff']
        return ['commits', 'files', 'diff']

    def layout(self, height, width):
        bottom = max(4, round(height * 0.25))
        top = height - bottom
        left = max(20, min(width - 20, width * 35 // 100))
        rects = {'commits': (top, 0, bottom, width), 'diff': (0, left, top, width - left)}
        if self.uncommitted:
            half = top // 2
            rects['unstaged'] = (0, 0, half, left)
            rects['staged'] = (half, 0, top - half, left)
        else:
            rects['files'] = (0, 0, top, left)
        self.rects = rects

    def inner(self, name):
        rect = self.rects.get(name)
        if not rect:
            return 1, 1
        return max(1, rect[2] - 2), max(1, rect[3] - 2)

    def put(self, y, x, text, attr=0):
        if not self.utf8:
            text = text.translate(ASCII_FALLBACK).encode(self.encoding, 'replace').decode(self.encoding)
        try:
            self.scr.addstr(y, x, text, attr)
        except curses.error:
            pass

    def draw_segs(self, y, x, width, segs, offset=0, sel_bg=None, sel_attr=0):
        col = used = 0
        for text, tw, fg, bg, at in segs:
            if used >= width:
                break
            if col + tw <= offset:
                col += tw
                continue
            piece, pw = slice_cols(text, max(0, offset - col), width - used)
            if pw:
                if sel_bg is not None and sel_bg >= 0:
                    fg, bg = readable_fg(fg), sel_bg
                self.put(y, x + used, piece, self.attr(fg, bg, at | sel_attr))
                used += pw
            col += tw
        if sel_bg is not None and used < width:
            self.put(y, x + used, ' ' * (width - used), self.attr(-1, sel_bg, sel_attr))

    def box(self, rect, title, focused, footer=None, footer_right=None, badge=None):
        y, x, h, w = rect
        battr = self.attr(curses.COLOR_CYAN, -1, curses.A_BOLD) if focused else self.attr()
        hz, vt, tl, tr, bl, br = self.border_chars
        self.put(y, x, tl + hz * (w - 2) + tr, battr)
        for row in range(y + 1, y + h - 1):
            self.put(row, x, vt, battr)
            self.put(row, x + w - 1, vt, battr)
        self.put(y + h - 1, x, bl + hz * (w - 2) + br, battr)
        room = w - 4
        if title and room > 2:
            segs = [seg(' %s ' % title, curses.COLOR_CYAN if focused else -1, curses.A_BOLD)]
            if badge:
                segs.append(seg('%s ' % badge, curses.COLOR_YELLOW, curses.A_BOLD))
            self.draw_segs(y, x + 2, room, segs)
        right_w = 0
        if footer_right and room > 2:
            text, attr = footer_right
            item = seg(' %s ' % text, *attr)
            right_w = min(item[1], room)
            self.draw_segs(y + h - 1, x + w - 2 - right_w, right_w, [item])
        if footer and room - right_w > 4:
            self.draw_segs(y + h - 1, x + 2, room - right_w - 1, [seg(' %s ' % footer, -1, curses.A_DIM)])

    def stale_badge(self):
        return '%s updating' % self.spinner()

    def draw_list(self, name, title, render, empty='', stale=False):
        rect = self.rects[name]
        y, x, h, w = rect
        view = self.views[name]
        focused = self.focus == name
        ih, iw = self.inner(name)
        view.top = max(0, min(view.top, len(view.items) - ih))
        footer = footer_right = None
        if name == 'commits':
            footer = 'Tab pane · ↑↓ select · s/u stage/unstage · D discard · v select range · C commit · ? help · Q quit'
            if self.message and time.monotonic() - self.message_time < 4:
                color = curses.COLOR_RED if self.message_error else curses.COLOR_GREEN
                footer_right = (self.message, (color, curses.A_BOLD))
        self.box(rect, title, focused, footer, footer_right, self.stale_badge() if stale else None)
        dim = curses.A_DIM if stale else 0
        if not view.items and empty:
            self.draw_segs(y + 1, x + 1, iw, [seg(empty, -1, curses.A_DIM)])
        show_sel = name == 'commits' or name == self.active
        lo, hi = view.selection() if show_sel else (-1, -2)
        sel_bg, sel_attr = self.selection_style(focused)
        for row in range(min(ih, len(view.items) - view.top)):
            i = view.top + row
            if lo <= i <= hi:
                self.draw_segs(y + 1 + row, x + 1, iw, render(view.items[i]), 0, sel_bg, sel_attr | dim)
            else:
                self.draw_segs(y + 1 + row, x + 1, iw, render(view.items[i]), 0, None, dim)

    def list_title(self, label, view):
        title = '%s (%d)' % (label, len(view.items))
        lo, hi = view.selection()
        if view.anchor is not None and hi > lo:
            title += ' · %d selected' % (hi - lo + 1)
        return title

    def render_commit(self, commit):
        if commit.rev is None:
            return [seg('● Uncommitted changes', curses.COLOR_MAGENTA, curses.A_BOLD)]
        return parse_ansi(commit.line)

    def render_file(self, entry):
        color = STATUS_STYLE.get(entry.status, -1)
        name = entry.path if not entry.old else '%s → %s' % (entry.old, entry.path)
        return [seg(entry.status or ' ', color, curses.A_BOLD), seg(' '), seg(name, color)]

    def draw_diff(self):
        rect = self.rects['diff']
        y, x, h, w = rect
        ih, iw = self.inner('diff')
        dv = self.diff
        dv.top = max(0, min(dv.top, len(dv.lines) - ih))
        dv.left = max(0, min(dv.left, dv.width - iw))
        position = None
        if dv.lines:
            last = min(len(dv.lines), dv.top + ih)
            pos = '%d-%d/%d' % (dv.top + 1, last, len(dv.lines))
            if dv.left:
                pos += ' col %d' % (dv.left + 1)
            position = (pos, (-1, curses.A_DIM))
        stale = bool(dv.lines) and self.diff_is_stale()
        self.box(rect, dv.title or 'Diff', self.focus == 'diff', None, position,
                 self.stale_badge() if stale else None)
        dim = curses.A_DIM if stale else 0
        if not dv.lines:
            if self.jobs['diff'].busy or self.lists_loading():
                text = 'Loading…'
            elif self.current_file() is None:
                text = 'No changes'
            else:
                text = 'No textual differences'
            self.draw_segs(y + 1, x + 1, iw, [seg(text, -1, curses.A_DIM)])
            return
        focused = self.focus == 'diff'
        lo, hi = dv.selection() if dv.raw is not None and (focused or dv.anchor is not None) else (-1, -2)
        sel_bg, sel_attr = self.selection_style(focused)
        for row in range(min(ih, len(dv.lines) - dv.top)):
            i = dv.top + row
            if lo <= i <= hi:
                self.draw_segs(y + 1 + row, x + 1, iw, dv.parsed(i), dv.left, sel_bg, sel_attr | dim)
            else:
                self.draw_segs(y + 1 + row, x + 1, iw, dv.parsed(i), dv.left, None, dim)

    def dialog_rect(self, height, width):
        w = min(width - 4, 78)
        h = min(height - 4, 16)
        return (height - h) // 2, (width - w) // 2, h, w

    def dialog_rows(self):
        height, width = self.scr.getmaxyx()
        return max(1, self.dialog_rect(height, width)[2] - 4)

    def draw_dialog(self, height, width):
        dialog = self.dialog
        y, x, h, w = self.dialog_rect(height, width)
        for row in range(h):
            self.put(y + row, x, ' ' * w, self.attr())
        if dialog.amend:
            title = 'Amend commit %s' % (self.head_state[0] or '')[:7]
        else:
            title = 'Commit'
        if dialog.files is not None:
            title += ' · %d staged file%s' % (dialog.files, '' if dialog.files == 1 else 's')
        if dialog.busy:
            footer = None
            badge = '%s %s' % (self.spinner(), 'amending' if dialog.amend else 'committing')
        else:
            footer = 'Ctrl-S %s · Enter new line · Esc cancel' % ('amend' if dialog.amend else 'commit')
            badge = None
        self.box((y, x, h, w), title, True, footer, None, badge)
        ih, iw = h - 4, w - 4
        error = []
        if dialog.error:
            error = [line for line in dialog.error.splitlines() if line.strip()][-max(1, ih // 2):]
            ih -= len(error)
        editor = dialog.editor
        crow, ccol = editor.scroll_into_view(max(1, ih), iw)
        dim = curses.A_DIM if dialog.busy else 0
        for row in range(max(0, min(ih, len(editor.lines) - editor.top))):
            i = editor.top + row
            attr = curses.A_BOLD if i == 0 else 0
            self.draw_segs(y + 2 + row, x + 2, iw, [seg(editor.lines[i], -1, attr | dim)], editor.left)
        if not editor.text:
            self.draw_segs(y + 2, x + 2, iw, [seg('Commit message (first line is the summary)', -1, curses.A_DIM)])
        for row, line in enumerate(error):
            self.draw_segs(y + 2 + ih + row, x + 2, iw, [seg(line, curses.COLOR_RED, curses.A_BOLD)])
        if dialog.busy or ih < 1:
            return None
        return y + 2 + crow, x + 2 + ccol

    def draw_confirm(self, height, width):
        confirm = self.confirm
        w = min(width - 4, 64)
        lines = textwrap.wrap(confirm.text, w - 4) or ['']
        h = min(height - 2, len(lines) + 4)
        y, x = (height - h) // 2, (width - w) // 2
        for row in range(h):
            self.put(y + row, x, ' ' * w, self.attr())
        self.box((y, x, h, w), confirm.title, True, 'y confirm · any other key cancels')
        for row, line in enumerate(lines[:h - 4]):
            self.draw_segs(y + 2 + row, x + 2, w - 4, [seg(line, -1, curses.A_BOLD)])

    def draw_help(self, height, width):
        w = min(width - 2, max(len(line) for line in HELP_LINES) + 4)
        h = min(height - 2, len(HELP_LINES) + 2)
        y, x = (height - h) // 2, (width - w) // 2
        for row in range(h):
            self.put(y + row, x, ' ' * w, self.attr())
        self.box((y, x, h, w), 'Help', True, 'press any key to close')
        for row, line in enumerate(HELP_LINES[:h - 2]):
            attr = curses.A_BOLD if line and not line.startswith(' ') else 0
            self.draw_segs(y + 1 + row, x + 2, w - 4, [seg(line, -1, attr)])

    def render(self):
        self.scr.erase()
        height, width = self.scr.getmaxyx()
        if height < 10 or width < 44:
            self.rects = {}
            self.put(0, 0, 'Terminal too small'[:width])
            self.scr.refresh()
            return
        self.layout(height, width)
        branch = self.head_state[1]
        self.draw_list('commits', 'Commits · %s' % display(branch) if branch else 'Commits', self.render_commit,
                       stale=self.commits_shown < self.commits_need)
        loading = self.lists_loading()
        if self.uncommitted:
            stale = self.status_loaded and self.status_stale()
            self.draw_list('unstaged', self.list_title('Unstaged', self.unstaged), self.render_file,
                           'Loading…' if loading else 'No unstaged changes', stale)
            if self.amend:
                title = self.list_title('Staged + HEAD %s' % (self.head_state[0] or '')[:7], self.staged)
            else:
                title = self.list_title('Staged', self.staged)
            self.draw_list('staged', title, self.render_file,
                           'Loading…' if loading else 'No staged changes', stale)
        else:
            rev = self.commits.current().rev
            self.draw_list('files', 'Files (%d) · %s' % (len(self.files.items), rev[:10]),
                           self.render_file, 'Loading…' if loading else 'No changed files')
        self.draw_diff()
        if self.show_help:
            self.draw_help(height, width)
        cursor = self.draw_dialog(height, width) if self.dialog is not None else None
        if self.confirm is not None:
            self.draw_confirm(height, width)
        self.set_cursor(cursor is not None)
        if cursor is not None:
            try:
                self.scr.move(*cursor)
            except curses.error:
                pass
        self.scr.refresh()

    # ----- input -----

    def set_focus(self, name):
        self.focus = name
        if name in ('unstaged', 'staged') and self.views[name].items and self.active != name:
            self.active = name
            self.load_diff()

    def cycle_focus(self, step):
        panes = [name for name in self.panes()
                 if name == self.focus or name not in ('unstaged', 'staged') or self.views[name].items]
        index = panes.index(self.focus) if self.focus in panes else 0
        self.set_focus(panes[(index + step) % len(panes)])

    def select(self, name, index, extend=False):
        view = self.views[name]
        if not view.items:
            return
        height = self.inner(name)[0]
        changed = view.select(index, height, extend)
        if name == 'commits':
            if changed:
                self.on_commit_changed()
            if self.more_commits and view.sel >= len(view.items) - height and not self.jobs['commits'].busy:
                self.commit_limit *= 2
                self.request_commits()
        elif changed or self.active != name:
            self.active = name
            self.load_diff()

    def list_key(self, name, ch):
        view = self.views[name]
        height = self.inner(name)[0]
        ranged = name in ('unstaged', 'staged')
        if ranged and ch == 27 and view.anchor is not None:
            view.anchor = None
        elif ranged and ch == ord('v'):
            view.anchor = None if view.anchor is not None else view.sel
        elif ranged and ch in EXTEND_KEYS:
            self.select(name, view.sel + (-1 if ch in EXTEND_UP_KEYS else 1), extend=True)
        elif ranged and view.anchor is not None and (ch in UP_KEYS or ch in DOWN_KEYS):
            self.select(name, view.sel + (-1 if ch in UP_KEYS else 1))
        elif ch in UP_KEYS:
            if name == 'staged' and view.sel == 0 and self.unstaged.items:
                self.focus = 'unstaged'
                self.select('unstaged', len(self.unstaged.items) - 1)
            else:
                self.select(name, view.sel - 1)
        elif ch in DOWN_KEYS:
            if name == 'unstaged' and view.sel >= len(view.items) - 1 and self.staged.items:
                self.focus = 'staged'
                self.select('staged', 0)
            else:
                self.select(name, view.sel + 1)
        elif ch in PGUP_KEYS:
            self.select(name, view.sel - page_step(height))
        elif ch in PGDN_KEYS:
            self.select(name, view.sel + page_step(height))
        elif ch in HOME_KEYS:
            self.select(name, 0)
        elif ch in END_KEYS:
            self.select(name, len(view.items) - 1)
        elif ch in ENTER_KEYS:
            self.set_focus(self.active if name == 'commits' else 'diff')
        elif ch in BACK_KEYS and name != 'commits':
            self.focus = 'commits'
        elif ch in LEFT_KEYS:
            self.diff.hscroll(-HSCROLL_STEP, self.inner('diff')[1])
        elif ch in RIGHT_KEYS:
            self.diff.hscroll(HSCROLL_STEP, self.inner('diff')[1])

    def diff_key(self, ch):
        height, width = self.inner('diff')
        dv = self.diff
        if ch in (ord('n'), ord('p')):
            hunks = dv.hunk_lines()
            current = dv.cursor if dv.raw is not None else dv.top
            if ch == ord('n'):
                target = next((i for i in hunks if i > current), None)
            else:
                target = next((i for i in reversed(hunks) if i < current), None)
            if target is not None:
                if dv.raw is not None:
                    dv.move_cursor(target - dv.cursor, height)
                dv.top = target
            return
        if dv.raw is not None and self.cursor_key(ch, height):
            return
        if ch in UP_KEYS:
            dv.scroll(-1, height)
        elif ch in DOWN_KEYS:
            dv.scroll(1, height)
        elif ch in PGUP_KEYS:
            dv.scroll(-page_step(height), height)
        elif ch in PGDN_KEYS:
            dv.scroll(page_step(height), height)
        elif ch in HOME_KEYS:
            dv.top = 0
        elif ch in END_KEYS:
            dv.scroll(len(dv.lines), height)
        elif ch in LEFT_KEYS:
            dv.hscroll(-HSCROLL_STEP, width)
        elif ch in RIGHT_KEYS:
            dv.hscroll(HSCROLL_STEP, width)
        elif ch == ord('0'):
            dv.left = 0
        elif ch in BACK_KEYS:
            self.focus = self.active

    def cursor_key(self, ch, height):
        dv = self.diff
        page = page_step(height)
        if ch == 27 and dv.anchor is not None:
            dv.anchor = None
        elif ch == ord('v'):
            dv.anchor = None if dv.anchor is not None else dv.cursor
        elif ch in UP_KEYS or ch in DOWN_KEYS:
            dv.move_cursor(-1 if ch in UP_KEYS else 1, height)
        elif ch in EXTEND_KEYS:
            dv.move_cursor(-1 if ch in EXTEND_UP_KEYS else 1, height, extend=True)
        elif ch in PGUP_KEYS or ch in PGDN_KEYS:
            delta = -page if ch in PGUP_KEYS else page
            dv.scroll(delta, height)
            dv.move_cursor(delta, height)
        elif ch in HOME_KEYS:
            dv.move_cursor(-len(dv.lines), height)
        elif ch in END_KEYS:
            dv.move_cursor(len(dv.lines), height)
        else:
            return False
        return True

    def diff_row(self, y, clamp=False):
        ry, _, rh, _ = self.rects['diff']
        dv = self.diff
        row = y - ry - 1
        if clamp:
            height = self.inner('diff')[0]
            if row < 0:
                dv.scroll(-1, height)
            elif row >= height:
                dv.scroll(1, height)
            row = max(0, min(row, height - 1))
        index = dv.top + row
        if 0 <= row < rh - 2 and index < len(dv.lines):
            return index
        return max(0, len(dv.lines) - 1) if clamp and dv.lines else None

    def list_row(self, name, y, clamp=False):
        view = self.views[name]
        height = self.inner(name)[0]
        row = y - self.rects[name][0] - 1
        if clamp:
            if row < 0:
                view.scroll(-1, height)
            elif row >= height:
                view.scroll(1, height)
            row = max(0, min(row, height - 1))
            return min(view.top + row, len(view.items) - 1)
        index = view.top + row
        return index if 0 <= row < height and index < len(view.items) else None

    def hit(self, y, x):
        for name, (ry, rx, rh, rw) in self.rects.items():
            if ry <= y < ry + rh and rx <= x < rx + rw:
                return name
        return None

    def mouse(self):
        try:
            _, x, y, _, state = curses.getmouse()
        except curses.error:
            return
        dv = self.diff
        if self.dragging and state & (curses.REPORT_MOUSE_POSITION | curses.BUTTON1_RELEASED):
            released = state & curses.BUTTON1_RELEASED
            if self.dragging == 'diff':
                index = self.diff_row(y, clamp=True)
                if index is not None:
                    dv.cursor = index
                if released and dv.anchor == dv.cursor:
                    dv.anchor = None
            else:
                view = self.views[self.dragging]
                self.select(self.dragging, self.list_row(self.dragging, y, clamp=True))
                if released and view.anchor == view.sel:
                    view.anchor = None
            if released:
                self.dragging = None
            return
        name = self.hit(y, x)
        if name is None:
            return
        if state & (WHEEL_UP | WHEEL_DOWN):
            delta = -WHEEL_STEP if state & WHEEL_UP else WHEEL_STEP
            if name == 'diff':
                self.diff.scroll(delta, self.inner('diff')[0])
            else:
                self.views[name].scroll(delta, self.inner(name)[0])
        elif state & CLICK:
            if name == 'diff':
                self.focus = 'diff'
                index = self.diff_row(y)
                if dv.raw is not None and index is not None:
                    dv.cursor = dv.anchor = index
                    self.dragging = 'diff'
                return
            view = self.views[name]
            index = self.list_row(name, y)
            if index is not None:
                self.focus = name
                view.anchor = None
                self.select(name, index)
                if name in ('unstaged', 'staged'):
                    view.anchor = index
                    self.dragging = name
            else:
                self.set_focus(name)

    def handle_key(self, ch):
        if self.confirm is not None:
            self.confirm_key(ch)
            return True
        if self.dialog is not None:
            self.dialog_key(ch)
            return True
        if self.show_help:
            if ch != curses.KEY_RESIZE:
                self.show_help = False
            return True
        if ch == ord('Q'):
            return False
        if ch == ord('?'):
            self.show_help = True
        elif ch == 9:
            self.cycle_focus(1)
        elif ch == curses.KEY_BTAB:
            self.cycle_focus(-1)
        elif ch in (ord('r'), curses.KEY_F5):
            self.refresh()
            self.flash('Refreshing')
        elif ch == curses.KEY_MOUSE:
            self.mouse()
        elif ch in (ord('s'), ord('u')):
            self.stage(ch == ord('s'))
        elif ch == ord('a'):
            self.toggle_amend()
        elif ch == ord('C'):
            self.open_commit()
        elif ch == ord('D'):
            self.discard()
        elif ch == ord('e'):
            self.edit_file()
        elif ch == ord('m'):
            self.merge_file()
        elif ch == curses.KEY_RESIZE:
            pass
        elif self.focus == 'diff':
            self.diff_key(ch)
        elif self.focus in self.views:
            self.list_key(self.focus, ch)
        return True

    def run(self):
        try:
            curses.curs_set(0)
        except curses.error:
            pass
        curses.mousemask(curses.ALL_MOUSE_EVENTS | curses.REPORT_MOUSE_POSITION)
        curses.mouseinterval(0)
        sys.stdout.write(MOUSE_DRAG_ON)
        sys.stdout.flush()
        saved = disable_flow_control()
        try:
            self.loop()
        finally:
            restore_tty(saved)
            sys.stdout.write(MOUSE_DRAG_OFF)
            sys.stdout.flush()

    def read_key(self):
        if self.dialog is None:
            return self.scr.getch()
        try:
            ch = self.scr.get_wch()
        except curses.error:
            return -1
        if isinstance(ch, str) and len(ch) == 1 and (ch < ' ' or ch == '\x7f'):
            return ord(ch)
        return ch

    def set_cursor(self, visible):
        if visible != self.cursor_visible:
            self.cursor_visible = visible
            try:
                curses.curs_set(1 if visible else 0)
            except curses.error:
                pass

    def loop(self):
        while True:
            self.drain()
            self.render()
            busy = self.busy()
            self.scr.timeout(20 if busy else 250)
            ch = self.read_key()
            if ch == -1:
                if not busy and time.monotonic() - self.last_activity >= REFRESH_INTERVAL:
                    self.tick()
                continue
            if not self.handle_key(ch):
                return


def disable_flow_control():
    try:
        fd = sys.stdin.fileno()
        saved = termios.tcgetattr(fd)
        attrs = termios.tcgetattr(fd)
        attrs[0] &= ~termios.IXON
        termios.tcsetattr(fd, termios.TCSANOW, attrs)
        curses.def_prog_mode()
        return fd, saved
    except (termios.error, OSError, ValueError, curses.error):
        return None


def restore_tty(saved):
    if saved:
        try:
            termios.tcsetattr(saved[0], termios.TCSANOW, saved[1])
        except termios.error:
            pass


def set_process_title(title):
    try:
        import setproctitle
        setproctitle.setproctitle(title)
        return
    except ImportError:
        pass
    encoded = title.encode()
    try:
        import ctypes
        ctypes.CDLL(None).prctl(PR_SET_NAME, ctypes.c_char_p(encoded), 0, 0, 0)
        with open('/proc/self/stat', 'rb') as f:
            fields = f.read().rsplit(b')', 1)[1].split()
        arg_start, arg_end = int(fields[45]), int(fields[46])
        if 0 < arg_start and arg_end - arg_start > len(encoded):
            ctypes.memset(arg_start, 0, arg_end - arg_start)
            ctypes.memmove(arg_start, encoded, len(encoded))
    except (OSError, AttributeError, ValueError, IndexError):
        pass


def main(argv):
    if len(argv) > 2 or (len(argv) == 2 and argv[1] in ('-h', '--help')):
        print('usage: %s [BRANCH]' % os.path.basename(argv[0]))
        return 0 if len(argv) == 2 else 2
    try:
        repo = Repo(argv[1] if len(argv) > 1 else None)
        if repo.ref is not None:
            repo.state()
    except (GitError, OSError) as e:
        print('error: %s' % e, file=sys.stderr)
        return 1
    set_process_title('git-tui')
    os.environ.setdefault('ESCDELAY', '25')
    locale.setlocale(locale.LC_ALL, '')
    try:
        curses.wrapper(lambda scr: App(scr, repo).run())
    except KeyboardInterrupt:
        pass
    except GitError as e:
        print('error: %s' % e, file=sys.stderr)
        return 1
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
