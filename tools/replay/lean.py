"""One blocking compiler request from inside the author's restricted workspace."""
from pathlib import Path
import json
import runpy
import secrets
import subprocess
import sys
import time


def source_checks(original: Path) -> int:
    """Use the pinned tests and tools, reading the author's current sources as data."""
    if not sys.flags.isolated or not original.is_dir():
        sys.exit("Run --records in the author workspace.")
    sys.path.insert(0, str(original.resolve()))
    failed = False
    checks = {
        "test_ratchet.py": ("test_source_metrics_do_not_rise",),
        "test_values.py": ("test_benchmark_citations_resolve",
                           "test_mathfin_sources_free_of_forbidden_text",
                           "test_module_docstrings_follow_the_doc_standard"),
    }
    for filename, names in checks.items():
        path = original / "tests" / filename
        suite = runpy.run_path(str(path)) if path.is_file() else {}
        for name in names:
            if name not in suite:
                print(f"Unavailable on this base: {name}")
                continue
            try:
                suite[name]()
            except AssertionError as e:
                failed = True
                print(f"{name} failed\n{str(e)[:2200]}")
    refused, advice = contents(original, Path.cwd())
    failed = failed or bool(refused)
    for message in refused:
        print(message)
    if advice:
        print("What a reader would send back. Follow it where it fits.")
        print("\n".join(advice[:20]))
    if (original / "tools/verify/ledger.py").is_file():
        print(f"{outdated(Path.cwd())} corpus entries need a new check after this change.")
    if failed:
        print("Repair the source or example. Do not edit tests, allowlists or thresholds.")
    return int(failed)


def contents(original: Path, root: Path) -> tuple[list[str], list[str]]:
    """What the added Lean text and corpus snippets may not hold, and advice on their style."""
    if not (original / "tools/verify/mathfinlib_index.py").is_file():
        return [], []
    sys.path.insert(1, str(Path(__file__).resolve().parent))
    from records import commands, placement, style
    from tools.verify.mathfinlib_index import strip_comments

    def lean(tree):
        found = {str(p.relative_to(tree)): p.read_text() for p in tree.glob("MathFin*/**/*.lean")}
        for path in sorted((tree / "benchmarks").glob("*.json")):
            data = json.loads(path.read_text())
            for row in data["theorems"] if isinstance(data, dict) else data:
                found[f"entry {row['id']}"] = row["code"]["lean"]
        return found

    old = lean(original)
    changed = [(name, old.get(name, ""), text) for name, text in lean(root).items() if text != old.get(name)]
    return ([m for name, before, after in changed if (m := commands(name, before, after, strip_comments))],
            [f"{name} {m}" for name, before, after in changed
             for m in (*placement(name, before, after), *style(before, after, strip_comments))])


def outdated(tree: Path) -> int:
    """Entries whose inputs changed, by the base's own ledger code. Reads the author's files as data."""
    from tools.verify import ledger
    ledger.REPO, ledger.BENCH_DIR = tree, tree / "benchmarks"
    ledger.LEDGER_PATH = tree / "verification_ledger.json"
    try:
        _, stale, missing = ledger.classify(ledger.InputHasher(), ledger.load_ledger())
    except (OSError, ValueError, KeyError) as e:
        sys.exit(f"The benchmarks or their imports do not load. {e}")
    return len(stale) + len(missing)


def main(target: str) -> int:
    original = Path(__file__).parent / "original"
    if target == "--source-checks":
        return source_checks(original)
    if original.is_dir():
        # Isolated mode leaves this folder off the path. The author cannot write here.
        sys.path.insert(0, str(Path(__file__).resolve().parent))
        from records import diagnostics
        messages = diagnostics(original, Path.cwd())
        for message in messages:
            print(message, flush=True)
        if target == "--records":
            # Collect independent failures in the same turn. Never run a candidate's
            # Python tests or import its tools. The supervisor repeats all gates later.
            result = subprocess.run([sys.executable, "-I", "-B", __file__, "--source-checks"],
                                    timeout=120)
            return int(bool(messages) or result.returncode != 0)
    path = Path(target)
    parts = path.with_suffix("").parts
    if (not path.is_file() or path.suffix != ".lean" or not parts[0].startswith("MathFin")
            or not all(x.isidentifier() for x in parts)):
        sys.exit("Use a relative MathFin*.lean path. Use MathFinProbe.lean for scratch work.")
    key = secrets.token_hex(8)
    (Path(".requests") / (key + "." + ".".join(parts))).touch(exist_ok=False)
    reply = Path(__file__).parent / (key + ".json")
    # Allow the supervisor to wait for a busy Lean slot before starting a cold check.
    for _ in range(34000):
        if reply.exists():
            result = json.loads(reply.read_text())
            print(result["log"])
            return result["exit"]
        time.sleep(0.1)
    sys.exit("Check timed out. The result is unknown.")


if __name__ == "__main__":
    raise SystemExit(main(*sys.argv[1:]))
