"""Structural guards for the benchmark verification ledger.

Presence-only: every benchmark entry must have a ledger row, and entry ids
must be globally unique (the ledger is keyed by id). Freshness — whether each
row's input hash still matches the entry's code + transitive MathFinLib imports +
toolchain pins — is deliberately NOT asserted here: a library edit legitimately
stales entries until re-verification, and the test suite must stay green in
that window. Freshness is checked by

    python3 -m tools.verify.ledger status   # exit 1 when stale/missing

run after any MathFinLib/ or benchmark edit (re-verify with `verify --stale`).
"""

import json
from collections import Counter
from pathlib import Path


def _benchmark_ids():
    for path in Path("benchmarks").glob("*.json"):
        data = json.loads(path.read_text())
        theorems = data.get("theorems", data) if isinstance(data, dict) else data
        for theorem in theorems:
            yield path.name, theorem["id"]


def test_benchmark_ids_are_globally_unique() -> None:
    counts = Counter(tid for _, tid in _benchmark_ids())
    dupes = {tid: n for tid, n in counts.items() if n > 1}
    assert not dupes, dupes


def test_every_benchmark_entry_has_a_ledger_row() -> None:
    ledger = json.loads(Path("verification_ledger.json").read_text())
    rows = set(ledger["entries"])
    missing = [(fname, tid) for fname, tid in _benchmark_ids() if tid not in rows]
    assert not missing, missing


def test_shard_spec_parses_one_based() -> None:
    from tools.verify.ledger import _parse_shard

    assert _parse_shard("1/12") == (0, 12)
    assert _parse_shard("12/12") == (11, 12)


def test_shards_partition_the_corpus_exactly_once() -> None:
    """The sweep is only sound if the shards cover every entry and none twice.

    A sharded sweep is the only way back to a fresh ledger after a pin bump, and
    a silent gap in the partition would leave entries stale while every shard
    reported success — the ledger would then claim less than it should, or (if
    a gap coincided with a `--fragment` merge) more.
    """
    from tools.verify.ledger import _parse_shard

    entries = list(range(len(list(_benchmark_ids()))))
    count = 12
    covered: list[int] = []
    for shard in range(1, count + 1):
        index, n = _parse_shard(f"{shard}/{count}")
        assert n == count
        covered += [e for i, e in enumerate(entries) if i % n == index]
    assert sorted(covered) == entries


_MODULE = '''module

/-! # A module

Prose. -/

/-- A docstring. -/
theorem foo (h : p) : p := by
  -- a step
  exact h

def s : String := "a -- b"
'''


def test_module_digest_ignores_prose() -> None:
    """A comment or docstring edit restales nothing: that is the digest's purpose."""
    from tools.verify.ledger import module_digest

    reworded = (_MODULE
                .replace("Prose. -/", "Prose,\nover two lines,\n\nwith a gap. -/")
                .replace("/-- A docstring. -/", "/-- A longer\ndocstring. -/\n-- and a note\n")
                .replace("-- a step", "-- the step that closes it")
                .replace("  exact h", "  exact h  -- done"))
    assert module_digest(reworded) == module_digest(_MODULE)


def test_module_digest_sees_code() -> None:
    """Any change Lean reads changes the digest: a token, an indentation, a string's
    contents (`--` inside a string is not a comment), a token's column."""
    from tools.verify.ledger import module_digest

    base = module_digest(_MODULE)
    for old, new in [("exact h", "exact (h)"),
                     ("  exact h", "   exact h"),
                     ('"a -- b"', '"a -- c"'),
                     ("  exact h", "  /- c -/ exact h")]:
        assert module_digest(_MODULE.replace(old, new)) != base, (old, new)


def test_module_digest_reads_guard_msgs_docstrings() -> None:
    """Under `#guard_msgs` a doc comment is the expected output, so it counts."""
    from tools.verify.ledger import module_digest

    pinned = "/-- info: 'foo' depends on axioms: [propext] -/\n#guard_msgs in\n#print axioms foo\n"
    assert module_digest(pinned) != module_digest(pinned.replace("[propext]", "[]"))


def test_strip_comments_respects_literals() -> None:
    from tools.verify.mathfinlib_index import strip_comments

    src = "def c := '\"' -- note\ndef s := \"x -- y /- z\" /- c /- d -/ e -/ h'\n"
    assert strip_comments(src) == "def c := '\"' \ndef s := \"x -- y /- z\"  h'\n"
    blanked = strip_comments(src, keep_columns=True)
    assert blanked == src.replace("-- note", " " * 7).replace("/- c /- d -/ e -/", " " * 17)


def test_adopt_takes_only_rows_for_the_current_inputs() -> None:
    """`adopt` restores a row only if it verified exactly the current inputs, under
    either hash scheme; the first source to have one wins."""
    from tools.verify.ledger import adopt_rows

    hashes = {"fresh": ("F", "f"), "new": ("N", "n"), "raw": ("R", "r"), "stale": ("S", "s")}
    ledger = {"entries": {"fresh": {"input_hash": "F"}, "stale": {"input_hash": "old"}}}
    sources = [{"new": {"input_hash": "N", "date": "first"}},
               {"new": {"input_hash": "N", "date": "second"},
                "raw": {"input_hash": "r", "date": "d"},
                "stale": {"input_hash": "S-before"}}]
    assert adopt_rows(hashes, ledger, sources) == (2, 1)
    assert ledger["entries"] == {"fresh": {"input_hash": "F"},
                                 "new": {"input_hash": "N", "date": "first"},
                                 "raw": {"input_hash": "R", "date": "d"},
                                 "stale": {"input_hash": "old"}}
