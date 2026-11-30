"""Rebuild the local square-root transfer checks; the combinatorial proof is in README.md."""

import os
from pathlib import Path
import subprocess
import sys


def main():
    directory = Path(__file__).resolve().parent
    for checker in ("check.py", "check_rotations.py"):
        subprocess.run([sys.executable, "-B", checker], cwd=directory, check=True)
    lean = os.environ.get("LEAN", "lean")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if "version 4.14.0," not in version:
        raise SystemExit(f"Use Lean 4.14.0 for this record. Found {version}")
    for source in ("Reachability.lean", "Exchange.lean"):
        run = subprocess.run([lean, "--trust=0", source], cwd=directory, check=True,
                             text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(run.stdout, end="")
        if "sorryAx" in run.stdout or "warning: declaration uses 'sorry'" in run.stdout:
            raise SystemExit(f"Incomplete proof in {source}")


if __name__ == "__main__":
    main()
