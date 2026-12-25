"""The gates' own rules, run by the agent in its container before it stops: ``gates``.

A refusal it finds here costs it minutes, and the same one after it has stopped costs a round. This decides nothing. The
gates apply the rules again, on a clean copy that no agent has touched.
"""
from __future__ import annotations

import json
from pathlib import Path
import shutil
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))

from tools.solver import gates, records, solve, verifier  # noqa: E402
from tools.verify import blueprint_issues as bi  # noqa: E402
from tools.verify.decl_index import DeclIndex  # noqa: E402

BIN = ".lake/build/bin/"


def run(*cmd, says="", timeout=900, ok=(0,)) -> bytes:
    done = subprocess.run([str(x) for x in cmd], capture_output=True, timeout=timeout)
    if done.returncode not in ok:
        said = (done.stdout + done.stderr).decode(errors="replace").strip()
        raise verifier.Rejected(f"{says or 'Failed: ' + ' '.join(map(str, cmd[:6]))}\n{said[-3500:]}")
    return done.stdout


def gate(tool, *args, **kw) -> bytes:
    return run("python3", "-B", "-m", tool, *args, **kw)


def new_lines(base: Path, files: list[str]) -> str:
    """The changed lines of the Lean files, as ``check_warnings`` reads them."""
    return "".join(run("git", "diff", "--no-index", "--unified=0", "--", base / p if (base / p).is_file() else "/dev/null", p,
                       ok=(0, 1)).decode() for p in files if p.endswith(".lean") and Path(p).is_file())


def refusals(tools: Path, src: Path) -> list[str]:
    base, scratch, state = tools / "original", src / "scratch", json.loads((tools / "job.json").read_text())
    index, fresh, nodes = Path(state["context"]) / "decl-index.json", scratch / "index.json", src / bi.NODES_JSON
    scratch.mkdir(exist_ok=True)
    known, files, found, sides = set(DeclIndex.load(index).decls), records.changed(base, src), [], []
    before, tagged = (base / bi.NODES_JSON).read_text(), set(verifier.tags((src / "MathFinLib/Blueprint.lean").read_text()))
    job = solve.job(tools.parent, state, files, known, "ready" if set(state["labels"]) <= tagged else "partial")
    with verifier.noted(found):
        verifier.scope(files)
    with verifier.noted(found):
        solve.untouched(base, src, state["labels"])
    with verifier.noted(found):
        sides += verifier.check_use(src, files, job, known)
    with verifier.noted(found):
        verifier.check_labels(set(verifier.blocks(before)), tagged, set(job["labels"]))
    said = run("bash", "-c", f"lake build {' '.join(gates.TARGETS)} 2>&1",
               says="The library does not build with this change, or not within 15 minutes. If no error is below, run `gates` again")
    with verifier.noted(found):
        verifier.check_warnings(new_lines(base, files), gates.warnings(said.decode()))
    codes, raw = gates.written(src, files, job), []
    for i, code in enumerate(codes.values()):
        (scratch / f"Entry{i}.lean").write_text(code)
    gates.each(found, [lambda: run("lake", "env", BIN + "mathfinlib_index", fresh, "2"),
                       lambda: raw.append(run("lake", "env", BIN + "blueprint_export", "MathFinLib.Blueprint").decode())])
    if not raw:
        return found
    after = verifier.exported(raw[0], before)
    nodes.write_text(after)  # the counts read this file, and it goes back at the end
    try:
        gates.each(found, gates.compiled(job, index, fresh, before, after, sides, codes, "scratch", run, gate))
    finally:
        shutil.copyfile(base / bi.NODES_JSON, nodes)
    return found


def main() -> int:
    tools, src = Path(sys.argv[1]), Path.cwd()
    if subprocess.run(["python3", "-I", "-B", tools / "records.py"]).returncode:
        print("The text alone is refused, so nothing was built.")
        return 1
    try:
        found = refusals(tools, src)
    except verifier.Rejected as e:
        found = [str(e)]
    print("\n\n".join(["Refused, for every reason below.", *found]) if found else "The gates accept this change.")
    return int(bool(found))


if __name__ == "__main__":
    sys.exit(main())
