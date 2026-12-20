"""One blocking compiler request from inside the author's restricted workspace."""
from pathlib import Path
import json
import secrets
import sys
import time


def main(target: str) -> int:
    original = Path(__file__).parent / "original"
    if original.is_dir():
        from records import diagnostics
        messages = diagnostics(original, Path.cwd())
        for message in messages:
            print(message, flush=True)
        if target == "--records":
            return int(bool(messages))
    path = Path(target)
    parts = path.with_suffix("").parts
    if (not path.is_file() or path.suffix != ".lean" or not parts[0].startswith("MathFin")
            or not all(x.isidentifier() for x in parts)):
        sys.exit("Use a relative MathFin*.lean path. Use MathFinProbe.lean for scratch work.")
    key = secrets.token_hex(8)
    (Path(".requests") / (key + "." + ".".join(parts))).touch(exist_ok=False)
    reply = Path(__file__).parent / (key + ".json")
    # Allow the supervisor to wait for a busy Lean slot before starting a cold check.
    for _ in range(3400):
        if reply.exists():
            result = json.loads(reply.read_text())
            print(result["log"])
            return result["exit"]
        time.sleep(0.1)
    sys.exit("Check timed out. The result is unknown.")


if __name__ == "__main__":
    raise SystemExit(main(*sys.argv[1:]))
