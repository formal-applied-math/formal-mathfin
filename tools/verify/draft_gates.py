"""Gates on a drafted statement, before anyone proves it.

The library's ratchets (``ratchet.py``, ``trunk_reach.py``, ``program_tree.py``) count debt on
the BUILT library, from the declaration index. A drafted theorem is not in that index yet, so
a statement that would raise a count is found only after the proof and the build are paid for.
These gates ask the same questions of the draft, in the daemon, for the cost of one elaboration:

* ``depth``       the statement's type consumes a declaration of the modules it was asked to
                  build on (``--pointer``) or of a blueprint node it builds on (``--object``).
                  It walks through the draft's own new declarations and never into the
                  library's, so a definition the draft writes through a library object counts
                  and a ``let`` over raw reals does not;
* ``map``         the statement reaches a declaration the blueprint tags
                  (``docs/blueprint_nodes.json``), the rule behind ``corpus_off_blueprint``;
* ``trunk``       the draft, statement AND proof, does not reach a price the pricing functional
                  has not founded (``trunk.toml``), the rule behind ``price_entries_off_trunk``;
* ``triviality``  ``first | rfl | simp`` closes the draft: it restates a definition and says
                  nothing;
* ``vacuity``     a fixed sweep of closers proves ``False`` from the draft's hypotheses;
* ``disproof``    the same sweep proves the negation of its conclusion.

``map`` and ``trunk`` read the library's own tables, never a copy of them. ``vacuity`` and
``disproof`` are one-sided: a clean proof is a verdict, a failed sweep only means "not shown",
never "sound". A gate that cannot answer (no daemon, a draft that does not elaborate) returns
``indeterminate``, which is not a pass.

    python3 -m tools.verify.draft_gates Draft.lean                       # map, trunk, triviality, vacuity, disproof
    python3 -m tools.verify.draft_gates Draft.lean --gate depth --pointer MathFinLib/Pricing/Foo.lean
    python3 -m tools.verify.draft_gates Draft.lean --print-probe vacuity  # the Lean text, no daemon
    python3 -m tools.verify.draft_gates --selftest   # the fixtures of tests/fixtures/draft_gates

Exit 0: every gate passed; 1: a gate rejected; 2: a gate could not answer. The elaboration goes
to the lean-repl daemon on 127.0.0.1:7878, the request ``scripts/lean-check.sh`` makes; with
``--direct`` or ``MATHFINLIB_LEAN_DIRECT=1`` (a GitHub runner, which has no daemon) it is one
``lake env lean`` per probe instead (``lake_check``). Host-side, stdlib only.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

DEPTH_MARKER = "depth-gate:"
MAP_MARKER = "map-gate:"
TRUNK_MARKER = "trunk-gate:"

#: the closers a vacuity or disproof probe tries, in order; each must close the goal outright
CLOSERS = ("grind", "(simp_all; done)", "(norm_num at *; done)", "(nlinarith; done)")
TRIVIALITY_TACTIC = "first | rfl | simp"

_DECL = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\][ \t]*)?(?:(?:private|protected|nonrec)[ \t]+)*"
    r"(?:theorem|lemma)[ \t]+([\w'.]+)", re.M)
_NEXT_COMMAND = re.compile(
    r"^(?:@\[[^\]]*\][ \t]*)?(?:(?:private|protected|nonrec|noncomputable)[ \t]+)*"
    r"(?:theorem|lemma|def|abbrev|example|instance|structure|class|inductive|end|namespace|"
    r"section|open|variable|set_option|/--|/-!)\b", re.M)
_SORRY = re.compile(r"(?<![\w.'])sorry(?![\w'])")
_PROOF_SORRY = re.compile(r":=\s*(?:by\s+)?sorry(?![\w'])")


class Unparsed(ValueError):
    """The text holds no theorem the gates can locate."""


# ---------------------------------------------------------------- locating the statement

def _header(text: str, start: int) -> tuple[int, int]:
    """(index of the type colon, index of the proof ``:=``) of the declaration whose name ends
    at ``start``. The colon is the first at bracket depth 0 that is not part of ``:=``."""
    depth, sep, i, n = 0, -1, start, len(text)
    while i < n:
        c = text[i]
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth -= 1
        elif c == ":" and depth == 0:
            if text[i + 1:i + 2] == "=":
                break
            sep = i
            break
        i += 1
    if sep < 0:
        raise Unparsed("no type separator `:` found")
    depth = 0
    for j in range(sep + 1, n):
        c = text[j]
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth -= 1
        elif c == ":" and depth == 0 and text[j + 1:j + 2] == "=":
            return sep, j
    raise Unparsed("no proof `:=` found")


def locate(text: str) -> tuple[str, int, int, int]:
    """(name, type colon, proof ``:=``, end of the declaration) of the draft's statement: the
    theorem whose proof is ``sorry``, else the first theorem. A draft may prove helper lemmas
    above its target, so the first declaration is not always the statement."""
    found = []
    for m in _DECL.finditer(text):
        try:
            sep, end = _header(text, m.end())
        except Unparsed:
            continue
        nxt = _NEXT_COMMAND.search(text, end + 2)
        stop = nxt.start() if nxt else len(text)
        found.append((m.group(1), sep, end, stop))
    if not found:
        raise Unparsed("no theorem or lemma found")
    marked = [f for f in found if _SORRY.search(text[f[2]:f[3]])]
    return marked[0] if len(marked) == 1 else found[0]


# ---------------------------------------------------------------- the goals

def _prove_with(text: str, tactic: str) -> str | None:
    name, sep, end, stop = locate(text)
    body, n = _PROOF_SORRY.subn(f":= by {tactic}", text[end:stop], count=1)
    return text[:end] + body + text[stop:] if n else None


def triviality_goal(text: str) -> str | None:
    """The draft with its ``sorry`` replaced by ``first | rfl | simp``; ``None`` with no
    ``:= [by] sorry`` to replace."""
    return _prove_with(text, TRIVIALITY_TACTIC)


def _swap_conclusion(text: str, conclusion: str) -> str | None:
    _name, sep, end, _stop = locate(text)
    swapped = text[:sep] + f": {conclusion} " + text[end:]
    return _prove_with(swapped, "first | " + " | ".join(CLOSERS))


def vacuity_goal(text: str) -> str | None:
    """The draft with its conclusion replaced by ``False`` and its proof by the closer sweep."""
    return _swap_conclusion(text, "False")


def disproof_goal(text: str) -> str | None:
    """The draft with its conclusion ``C`` replaced by ``¬ (C)`` and its proof by the sweep."""
    _name, sep, end, _stop = locate(text)
    return _swap_conclusion(text, f"¬ ({text[sep + 1:end].strip()})")


# ---------------------------------------------------------------- the structural probes

def _names(names) -> str:
    return ", ".join(f"`{n}" for n in names)


def module_of(pointer: str) -> str:
    """``MathFinLib/Pricing/Foo.lean`` -> ``MathFinLib.Pricing.Foo``."""
    return pointer.removesuffix(".lean").replace("/", ".")


def depth_probe(text: str, qualified: str, modules: list[str], objects: list[str]) -> str:
    """The draft plus a ``run_cmd`` that throws under ``depth-gate:`` unless the theorem's type
    consumes a constant declared in one of ``modules`` or one of ``objects``. The walk passes
    through the draft's own declarations (types and bodies), never through the library's."""
    meta = (
        "\nopen Lean in\nrun_cmd do\n"
        "  let env ← getEnv\n"
        f"  let some ci := env.find? `{qualified}\n"
        f'    | throwError "{DEPTH_MARKER} declaration {qualified} not found"\n'
        "  let mods := env.header.moduleNames\n"
        f"  let ptr : List Name := [{_names(modules)}]\n"
        f"  let objs : NameSet := ([{_names(objects)}] : List Name).foldl (·.insert ·) {{}}\n"
        "  let mut seen : NameSet := {}\n"
        "  let mut todo : Array Name := ci.type.getUsedConstants\n"
        "  let mut hit := false\n"
        "  while !todo.isEmpty do\n"
        "    let c := todo.back!\n"
        "    todo := todo.pop\n"
        "    if seen.contains c then continue\n"
        "    seen := seen.insert c\n"
        "    if objs.contains c then hit := true\n"
        "    match env.getModuleIdxFor? c with\n"
        "    | some i => if ptr.contains mods[i.toNat]! then hit := true\n"
        "    | none =>\n"
        "      if let some d := env.find? c then\n"
        "        todo := todo ++ d.type.getUsedConstants\n"
        "        if let some v := d.value? true then\n"
        "          todo := todo ++ v.getUsedConstants\n"
        "  unless hit do\n"
        f'    throwError "{DEPTH_MARKER} the statement consumes no declaration of the modules '
        'or objects it was asked to build on"\n')
    return text.rstrip() + "\n" + meta


def reach_probe(text: str, qualified: str, *, root: str = "MathFinLib", anchors=(), prices=(),
                functional=(), through_proof: bool = False) -> str:
    """The draft plus a ``run_cmd`` that walks from the theorem's type (and, with
    ``through_proof``, its proof) through the types and bodies of declarations of ``root`` and
    of the draft itself, and throws

    * under ``map-gate:`` when ``anchors`` is non-empty and none is reached;
    * under ``trunk-gate:`` when a member of ``prices`` is reached and none of ``functional``.

    A theorem met on the way counts through its proof, as in the declaration index."""
    walk_proof = ("  todo := todo ++ ((ci.value? true).map (·.getUsedConstants)).getD #[]\n"
                  if through_proof else "")
    need_map = (f'  unless hit do\n    throwError "{MAP_MARKER} the statement reaches no '
                'declaration of the program map"\n' if anchors else "")
    meta = (
        "\nopen Lean in\nrun_cmd do\n"
        "  let env ← getEnv\n"
        f"  let some ci := env.find? `{qualified}\n"
        f'    | throwError "{MAP_MARKER} declaration {qualified} not found"\n'
        "  let mods := env.header.moduleNames\n"
        f"  let anchors : NameSet := ([{_names(anchors)}] : List Name).foldl (·.insert ·) {{}}\n"
        f"  let prices : NameSet := ([{_names(prices)}] : List Name).foldl (·.insert ·) {{}}\n"
        f"  let functional : NameSet := ([{_names(functional)}] : List Name).foldl "
        "(·.insert ·) {}\n"
        "  let own (c : Name) : Bool :=\n"
        "    match env.getModuleIdxFor? c with\n"
        f"    | some i => mods[i.toNat]!.getRoot == `{root}\n"
        "    | none => true\n"
        "  let mut seen : NameSet := {}\n"
        "  let mut todo : Array Name := ci.type.getUsedConstants\n"
        + walk_proof +
        "  let mut hit := false\n"
        "  let mut price : Option Name := none\n"
        "  let mut onTrunk := false\n"
        "  while !todo.isEmpty do\n"
        "    let c := todo.back!\n"
        "    todo := todo.pop\n"
        "    if seen.contains c then continue\n"
        "    seen := seen.insert c\n"
        "    if !own c then continue\n"
        "    if anchors.contains c then hit := true\n"
        "    if functional.contains c then onTrunk := true\n"
        "    if prices.contains c && price.isNone then price := some c\n"
        "    if let some d := env.find? c then\n"
        "      todo := todo ++ d.type.getUsedConstants\n"
        "      match d with\n"
        "      | .defnInfo v => todo := todo ++ v.value.getUsedConstants\n"
        "      | .thmInfo v => todo := todo ++ v.value.getUsedConstants\n"
        "      | .opaqueInfo v => todo := todo ++ v.value.getUsedConstants\n"
        "      | .inductInfo v => todo := todo ++ v.ctors.toArray\n"
        "      | _ => pure ()\n"
        + need_map +
        "  if let some p := price then\n"
        "    unless onTrunk do\n"
        f'      throwError m!"{TRUNK_MARKER} the statement reaches the price {{p}}, which the '
        'library has not founded on its pricing functional"\n')
    return text.rstrip() + "\n" + meta


# ---------------------------------------------------------------- the library's own tables

def library_scope() -> dict:
    """The map's anchors (the declarations ``MathFinLib/Blueprint.lean`` tags, as exported to
    ``docs/blueprint_nodes.json``) and the trunk table of ``trunk.toml``."""
    from . import program_tree, trunk_reach

    table = trunk_reach.load_table()
    return {"anchors": sorted(n["name"] for n in program_tree.load_nodes()
                              if (n.get("name") or "").startswith("MathFinLib.")),
            "prices": table["prices"], "functional": sorted(table["anchors"])}


# ---------------------------------------------------------------- reading the daemon's reply

def _errors(reply: dict) -> list[str]:
    return [str(e) for e in reply.get("errors") or []]


def marker_verdict(reply: dict, *markers: str) -> dict:
    """``{rejected, indeterminate, verdict}``: the gate rejects when the reply carries an error
    under one of ``markers``. An error with no marker means the draft did not elaborate (or the
    daemon failed), so the probe never ran: no verdict."""
    errs = _errors(reply)
    marked = [e for e in errs if any(m in e for m in markers)]
    if marked:
        return {"rejected": True, "indeterminate": False, "verdict": "; ".join(marked[:2])}
    if errs:
        return {"rejected": False, "indeterminate": True,
                "verdict": "the draft did not elaborate: " + errs[0][:160]}
    return {"rejected": False, "indeterminate": False, "verdict": ""}


def closed_verdict(reply: dict, what: str) -> dict:
    """The sweep closed the goal when the reply has no error and no ``sorry`` left. An error is
    the healthy case (no closer applied) and so is no verdict either way, except that a daemon
    failure is reported as indeterminate."""
    errs = _errors(reply)
    if any(e.startswith(("daemon error", "empty input")) for e in errs):
        return {"rejected": False, "indeterminate": True, "verdict": errs[0][:160]}
    closed = not errs and reply.get("sorry_count", 0) == 0
    return {"rejected": closed, "indeterminate": False,
            "verdict": f"closed by the sweep: {what}" if closed else ""}


# ---------------------------------------------------------------- elaborating without the daemon

_MESSAGE = re.compile(r"^.*?:\d+:\d+: (error|warning|info)(?:\([^)]+\))?: ?(.*)$")


def parse_lean_output(output: str) -> dict:
    """Lean's own messages, in the daemon's reply shape: ``errors``, ``warnings`` and
    ``sorry_count`` (the warnings that a declaration uses ``sorry``). A message runs from its
    ``file:line:col: severity:`` header to the next header."""
    msgs: list[list[str]] = []
    for line in output.splitlines():
        m = _MESSAGE.match(line)
        if m:
            msgs.append([m.group(1), m.group(2)])
        elif msgs:
            msgs[-1][1] += "\n" + line
    errors = [text for sev, text in msgs if sev == "error"]
    warnings = [text for sev, text in msgs if sev == "warning"]
    return {"errors": errors, "warnings": warnings,
            "sorry_count": sum("declaration uses 'sorry'" in w for w in warnings)}


def without_auto_implicit(text: str) -> str:
    """``text`` with ``set_option autoImplicit false`` after its imports, as the build has it."""
    lines = text.splitlines()
    last = max((i for i, l in enumerate(lines) if re.match(r"(public )?import ", l)), default=-1)
    return "\n".join(lines[:last + 1] + ["set_option autoImplicit false"] + lines[last + 1:]) + "\n"


def lake_check(text: str, timeout: float) -> dict:
    """Elaborate ``text`` with one ``lake env lean`` from the repository root, and answer in the
    daemon's reply shape. Raises ``OSError`` when Lean does not finish or exits with no message."""
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False, encoding="utf-8") as f:
        f.write(without_auto_implicit(text))
    try:
        run = subprocess.run(["lake", "env", "lean", f.name], capture_output=True, text=True,
                             timeout=timeout)
    except subprocess.TimeoutExpired as e:
        raise OSError(f"lean did not finish in {timeout:.0f} s") from e
    finally:
        os.unlink(f.name)
    reply = parse_lean_output(run.stdout + run.stderr)
    if run.returncode != 0 and not reply["errors"]:
        raise OSError(f"lean exited with {run.returncode}: {(run.stdout + run.stderr)[-300:]}")
    return reply


def checker(direct: bool, timeout: float):
    """``check(lean_text) -> reply``: the daemon, or ``lake_check`` when ``direct`` or
    ``MATHFINLIB_LEAN_DIRECT=1``."""
    if direct or os.environ.get("MATHFINLIB_LEAN_DIRECT") == "1":
        return lambda t: lake_check(t, timeout)
    from .ledger import daemon_check

    return lambda t: daemon_check(t, timeout)


# ---------------------------------------------------------------- the gates

GATES = ("depth", "map", "trunk", "triviality", "vacuity", "disproof")
DEFAULT_GATES = ("map", "trunk", "triviality", "vacuity", "disproof")


def probe_text(gate: str, text: str, *, root: str = "MathFinLib", namespace: str = "",
               pointers=(), objects=(), scope: dict | None = None) -> str | None:
    """The Lean text a gate elaborates; ``None`` when the gate does not apply (``depth`` with
    nothing to build on, a draft with no ``sorry`` to replace)."""
    name = locate(text)[0]
    qualified = f"{namespace}.{name}" if namespace else name
    if gate == "depth":
        mods = [module_of(p) for p in pointers if p.endswith(".lean")]
        return depth_probe(text, qualified, mods, list(objects)) if mods or objects else None
    if gate in ("map", "trunk"):
        scope = library_scope() if scope is None else scope
        if gate == "map":
            return reach_probe(text, qualified, root=root, anchors=scope["anchors"])
        return reach_probe(text, qualified, root=root, prices=scope["prices"],
                           functional=scope["functional"], through_proof=True)
    return {"triviality": triviality_goal, "vacuity": vacuity_goal,
            "disproof": disproof_goal}[gate](text)


def judge(gate: str, reply: dict) -> dict:
    """The verdict of ``gate`` on the daemon's reply to its probe."""
    if gate == "depth":
        return marker_verdict(reply, DEPTH_MARKER)
    if gate == "map":
        return marker_verdict(reply, MAP_MARKER)
    if gate == "trunk":
        return marker_verdict(reply, TRUNK_MARKER)
    if gate == "triviality":
        return closed_verdict(reply, "`first | rfl | simp` closes it, no content")
    if gate == "vacuity":
        return closed_verdict(reply, "`False` follows from the hypotheses")
    return closed_verdict(reply, "the negation of the conclusion follows")


def run_gate(gate: str, text: str, check, **kwargs) -> dict:
    """Run one gate with ``check(lean_text) -> reply`` (``ledger.daemon_check``-shaped)."""
    try:
        probe = probe_text(gate, text, **kwargs)
    except Unparsed as e:
        return {"gate": gate, "rejected": False, "indeterminate": True, "verdict": str(e)}
    if probe is None:
        return {"gate": gate, "rejected": False, "indeterminate": False,
                "verdict": "does not apply", "skipped": True}
    try:
        reply = check(probe)
    except (OSError, ValueError) as e:
        return {"gate": gate, "rejected": False, "indeterminate": True,
                "verdict": f"daemon: {e!r}"[:160]}
    return {"gate": gate, **judge(gate, reply)}


FIXTURES = Path("tests/fixtures/draft_gates")


def selftest(check, fixtures: Path = FIXTURES) -> list[str]:
    """Run each fixture's gates against `check` and compare with `expected.json`
    (`{file: {gate: "pass" | "reject"}}`); the mismatches, as messages. An indeterminate answer
    is a mismatch: the gate's Lean did not run."""
    expected = json.loads((fixtures / "expected.json").read_text(encoding="utf-8"))
    out = []
    for name, gates in expected.items():
        text = (fixtures / name).read_text(encoding="utf-8")
        for gate, want in gates.items():
            r = run_gate(gate, text, check)
            got = "indeterminate" if r["indeterminate"] else "reject" if r["rejected"] else "pass"
            print(f"{name:<14} {gate:<11} {got:<13} {r['verdict'][:100]}", flush=True)
            if got != want:
                out.append(f"{name} {gate}: expected {want}, got {got} ({r['verdict'][:200]})")
    return out


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(prog="python3 -m tools.verify.draft_gates",
                                 description="Gates on a drafted Lean statement.")
    ap.add_argument("draft", nargs="?", help="Lean file: the draft statement, its proof `sorry`")
    ap.add_argument("--gate", action="append", choices=GATES,
                    help="gate to run (repeatable; default: all but depth)")
    ap.add_argument("--pointer", action="append", default=[],
                    help="library module the statement must build on (depth)")
    ap.add_argument("--object", action="append", default=[], dest="objects",
                    help="fully qualified declaration the statement must build on (depth)")
    ap.add_argument("--root", default="MathFinLib", help="root namespace of the library's own modules")
    ap.add_argument("--namespace", default="", help="namespace the draft declares its theorem in")
    ap.add_argument("--timeout", type=float, default=300)
    ap.add_argument("--print-probe", choices=GATES, help="print the Lean text of one gate and exit")
    ap.add_argument("--selftest", action="store_true",
                    help=f"run the fixtures of {FIXTURES} and compare with their expected verdicts")
    ap.add_argument("--direct", action="store_true",
                    help="elaborate with `lake env lean`, not the daemon (also MATHFINLIB_LEAN_DIRECT=1)")
    args = ap.parse_args(argv)
    if args.selftest:
        bad = selftest(checker(args.direct, args.timeout))
        print("\n".join(bad) or "selftest: every gate answered as expected")
        return 1 if bad else 0
    if not args.draft:
        ap.error("a draft file is needed")

    text = Path(args.draft).read_text(encoding="utf-8")
    kwargs = {"root": args.root, "namespace": args.namespace, "pointers": args.pointer, "objects": args.objects}
    if args.print_probe:
        print(probe_text(args.print_probe, text, **kwargs) or "does not apply")
        return 0

    check = checker(args.direct, args.timeout)
    results = [run_gate(g, text, check, **kwargs) for g in args.gate or DEFAULT_GATES]
    print(json.dumps(results, indent=2, ensure_ascii=False))
    if any(r["rejected"] for r in results):
        return 1
    return 2 if any(r["indeterminate"] for r in results) else 0


if __name__ == "__main__":
    sys.exit(main())
