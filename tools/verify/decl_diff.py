"""What a change did to the library's declarations: ``decl_diff BASE HEAD``.

Physlib's ``check_golf`` (a PR changes proofs, not statements) and ``pr_summary`` (a
declaration-level changelog) are both a diff of two declaration indexes, so they are one
tool here. Given the ``decl-index.json`` of the base and of the head:

* **added** / **removed** declarations;
* **renamed**: removed and added with the same statement hash and kind (the release
  notes list renames, since CLAUDE.md leaves no alias behind);
* **statement changed**: same name, different statement hash. A golf or refactor PR
  should have none; an entry here is a changed claim, and the ledger re-verifies its
  corpus entries.

    python3 -m tools.verify.decl_diff base.json head.json            # markdown summary
    python3 -m tools.verify.decl_diff base.json head.json --no-statement-changes   # gate

Exit status 1 under ``--no-statement-changes`` when any public statement changed.
Statement hashes are stable within a toolchain; across a pin bump every hash may move,
so the diff refuses to compare indexes built on different toolchains. CI uses
``--names-on-toolchain-change`` to report added and removed public names in that case.
"""

from __future__ import annotations

import argparse
from collections import defaultdict

from .decl_index import DeclIndex, IndexedDecl
from .migrate_mathfinlib import rewrite_text


def diff(base: DeclIndex, head: DeclIndex):
    b, h = base.decls, head.decls
    removed = [b[n] for n in b.keys() - h.keys()]
    added = [h[n] for n in h.keys() - b.keys()]
    changed = [(b[n], h[n]) for n in b.keys() & h.keys()
               if b[n].type_hash != h[n].type_hash]

    by_sig: dict[tuple[str, str], list[IndexedDecl]] = defaultdict(list)
    for d in added:
        by_sig[(d.kind, d.type_hash)].append(d)
    renamed: list[tuple[IndexedDecl, IndexedDecl]] = []
    for d in sorted(removed, key=lambda d: d.name):
        cands = by_sig.get((d.kind, d.type_hash))
        if cands:
            renamed.append((d, cands.pop(0)))
    renamed_old = {o.name for o, _ in renamed}
    renamed_new = {n.name for _, n in renamed}
    removed = sorted((d for d in removed if d.name not in renamed_old), key=lambda d: d.name)
    added = sorted((d for d in added if d.name not in renamed_new), key=lambda d: d.name)
    changed.sort(key=lambda p: p[0].name)
    return added, removed, renamed, changed


def _public(ds):
    return [d for d in ds if not d.private]


def render(added, removed, renamed, changed) -> str:
    out = ["## Declaration changes", ""]
    pub_changed = [(o, n) for o, n in changed if not n.private]
    out.append(
        f"{len(_public(added))} added, {len(_public(removed))} removed, "
        f"{len([1 for o, n in renamed if not n.private])} renamed, "
        f"**{len(pub_changed)} statement(s) changed** (public declarations; private ones "
        "are listed but not counted).")

    def section(title, rows):
        if rows:
            out.extend(["", f"### {title}", ""])
            out.extend(rows)

    section("Statement changed", [
        f"- `{n.short_name}`{' (private)' if n.private else ''} — `{n.path}:{n.line}`"
        for o, n in changed])
    section("Renamed", [
        f"- `{o.short_name}` → `{n.short_name}`{' (private)' if n.private else ''}"
        for o, n in renamed])
    section("Removed", [f"- `{d.short_name}` ({d.kind})" for d in _public(removed)])
    section("Added", [f"- `{d.short_name}` ({d.kind}) — `{d.path}:{d.line}`"
                      for d in _public(added)])
    return "\n".join(out) + "\n"


def mathfinlib_migration(base: DeclIndex, head: DeclIndex) -> list[str]:
    """Check public names, modules, kinds and displayed types after the prefix migration."""
    expected = {rewrite_text(d.name): d for d in _public(base.decls.values())}
    actual = {d.name: d for d in _public(head.decls.values())}
    errors = [*(f"missing {n}" for n in sorted(expected.keys() - actual.keys())),
              *(f"extra {n}" for n in sorted(actual.keys() - expected.keys()))]
    for name in sorted(expected.keys() & actual.keys()):
        old, new = expected[name], actual[name]
        if new.module != rewrite_text(old.module) or new.kind != old.kind:
            errors.append(f"changed module or kind for {name}")
        # The longer prefix can wrap a pretty-printed type at different columns.
        if new.type.split() != rewrite_text(old.type).split():
            errors.append(f"changed type for {name}")
    return errors


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(prog="python3 -m tools.verify.decl_diff")
    ap.add_argument("base")
    ap.add_argument("head")
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--no-statement-changes", action="store_true",
                      help="exit 1 if any public statement changed (golf/refactor gate)")
    mode.add_argument("--names-on-toolchain-change", action="store_true",
                      help="report public name changes when statement hashes are incomparable")
    mode.add_argument("--mathfinlib-migration", action="store_true",
                      help="check public declarations modulo the MathFinLib rename")
    args = ap.parse_args(argv)
    base, head = DeclIndex.load(args.base), DeclIndex.load(args.head)
    if base.toolchain != head.toolchain:
        print(f"toolchains differ ({base.toolchain} vs {head.toolchain}): statement hashes "
              "are not comparable across a pin bump.")
        if not args.names_on_toolchain_change:
            return 2
        before = {d.name for d in _public(base.decls.values())}
        after = {d.name for d in _public(head.decls.values())}
        print(f"\nPublic declaration names: {len(after - before)} added, {len(before - after)} removed.")
        for label, names in (("Added", after - before), ("Removed", before - after)):
            for name in sorted(names):
                print(f"- {label} `{name}`")
        return 0
    if args.mathfinlib_migration:
        errors = mathfinlib_migration(base, head)
        if errors:
            print(f"MathFinLib migration has {len(errors)} unexpected declaration changes:")
            for error in errors[:60]:
                print(f"- {error}")
            return 1
        print(f"MathFinLib migration preserves the displayed types, kinds, and modules of "
              f"{len(_public(head.decls.values()))} public declarations after the rename.")
        return 0
    added, removed, renamed, changed = diff(base, head)
    print(render(added, removed, renamed, changed), end="")
    if args.no_statement_changes and any(not n.private for _, n in changed):
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
