"""The counts on the RiO 2026 slides, recomputed from the working tree.

    python3 talks/rio-2026/counts.py          (from the repository root; standard library only)

The Mathlib figures on slides 4 and 6 are not computed here: they count the pinned sources in
the verify image (see README.md).
"""
import collections
import json
import pathlib
import re
import tomllib

ROOT = pathlib.Path(__file__).resolve().parents[2]


def main() -> None:
    status = collections.Counter()
    for f in sorted((ROOT / "benchmarks").glob("*.json")):
        data = json.loads(f.read_text())
        for entry in data["theorems"] if isinstance(data, dict) else data:
            status[entry.get("metadata", {}).get("formalization_status", "?")] += 1
    print("corpus entries:", sum(status.values()), dict(status))

    files = sorted((ROOT / "MathFin").rglob("*.lean"))
    print("MathFin modules:", len(files), "| lines:", sum(f.read_text().count("\n") for f in files))
    print("toolchain:", (ROOT / "lean-toolchain").read_text().strip())

    data = json.loads((ROOT / "docs/research-problems/problems.json").read_text())
    problems = data["problems"] if isinstance(data, dict) else data
    print("open-problem catalogue:", len(problems),
          dict(collections.Counter(p.get("mathematical_status") for p in problems)))

    data = json.loads((ROOT / "docs/blueprint_nodes.json").read_text())
    nodes = data["nodes"] if isinstance(data, dict) and "nodes" in data else data
    print("blueprint nodes proved:", len(nodes))
    frontier = tomllib.loads((ROOT / "docs/blueprint_frontier.toml").read_text())
    print("blueprint frontier:", {k: len(v) for k, v in frontier.items() if isinstance(v, (list, dict))})

    readme = (ROOT / "README.md").read_text()
    section = re.search(r"## Contributors\n(.*?)\n## ", readme, re.S)
    listed = [l for l in section.group(1).splitlines() if l.strip().startswith(("-", "*"))]
    print("contributors listed in README.md:", len(listed))


if __name__ == "__main__":
    main()
