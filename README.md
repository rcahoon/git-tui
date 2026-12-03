# git-tui

A terminal UI for browsing a Git repository. Pure Python 3.8+ standard library (curses); no dependencies.

```
./git-tui.py [BRANCH]
```

- **Bottom pane:** commits on the current branch (`git log --oneline`), with an "Uncommitted changes" entry at the top. With `BRANCH` (any branch, tag, or commit), the bottom pane lists that branch's commits and the "Uncommitted changes" entry is omitted, so staging and committing are unavailable.
- **Left pane:** files changed in the selected commit. For uncommitted changes it shows unstaged changes on top and staged changes below.
- **Right pane:** `git diff` output for the selected file, in color.

Navigating:

- `Tab`/`Shift-Tab` switch pane
- `↑↓`/`jk` move or scroll
- `PgUp`/`PgDn` (half a page)
- `g`/`G` top/bottom
- `←→`/`hl` scroll the diff horizontally
- `n`/`p` next/previous hunk
- `Enter`/`Esc` go to the next/previous pane
- `r` refresh
- `e` open the selected file in the Git editor
- `m` run `git mergetool` on the selected unmerged (`U`) file
- `?` help
- `Q` (Shift-Q) quit
- Mouse: click to focus a pane and select an item, wheel to scroll.

Staging (with "Uncommitted changes" selected):

- `s` / `u` stage / unstage the selected files. In the Unstaged and Staged lists, press `v` (or `Shift-↑↓`, `J`/`K`, or drag with the mouse) to select a range of files; `Esc` clears it.
- `D` (Shift-D) discards the selected unstaged files, or the selected unstaged lines in the diff pane, after asking to confirm (`y`). It discards working-tree changes and deletes untracked files. Staged changes can't be discarded; unstage them first.
- `C` (Shift-C) opens a dialog for the commit message and commits the staged changes. `Enter` adds a line, `Ctrl-S` commits, `Esc` cancels and keeps the draft. In amend mode it amends HEAD instead, starting from HEAD's message, and amend mode turns off afterwards.
- `a` toggles amend mode: the Staged list (and its diffs) show the staged changes combined with the HEAD commit's changes, i.e. what the commit would contain if amended. `u` then removes changes from that preview by resetting them to the HEAD commit's parent.
- In the diff pane, a line cursor appears. Press `v` (or `Shift-↑↓`, `J`/`K`, or drag with the mouse) to select a range, then `s` / `u` to stage / unstage only those lines. With only a hunk header (`@@`) selected, `s` / `u` apply to its whole hunk; a multi-line selection includes only the lines in it, so it can span hunks. `Esc` clears the selection.
