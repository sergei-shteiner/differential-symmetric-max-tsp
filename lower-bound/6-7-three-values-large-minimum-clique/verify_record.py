"""Run finite tour checks and rebuild the Lean source and its archived import."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


def main():
    directory = Path(__file__).resolve().parent
    subprocess.run([sys.executable, "-B", "check.py"], cwd=directory, check=True)
    lean = os.environ.get("LEAN") or shutil.which("lean") or str(Path.home() / ".elan/bin/lean")
    version = subprocess.check_output([lean, "--version"], cwd=directory, text=True)
    if "version 4.14.0," not in version:
        raise SystemExit(f"Use Lean 4.14.0 for this record. Found {version.strip()}")
    binary = directory.parent / "4-5-two-values"
    with tempfile.TemporaryDirectory() as output:
        env = dict(os.environ, LEAN_PATH=output)
        subprocess.run([lean, "--trust=0", "-o", str(Path(output) / "algorithm_lifting.olean"),
                        "algorithm_lifting.lean"], cwd=binary, env=env, check=True,
                       stdout=subprocess.DEVNULL)
        result = subprocess.run([lean, "--trust=0", "Block.lean"], cwd=directory, env=env,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        print(result.stdout, end="")
        result.check_returncode()
        reports = re.findall(r"'([^']+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)",
                             result.stdout, flags=re.DOTALL)
        local = ("arrangement_safe", "arrangement_counts", "forest_surplus", "normalized_internal",
                 "exchange", "prepayment", "transfer", "penalty_spread")
        names = {"LargeMinimumClique." + name for name in local}
        names.update(("BinaryTourLifting.exchange_vertices", "BinaryTourLifting.orient_all"))
        assert {name for name, _ in reports} == names
        for name, axioms in reports:
            assert set(axioms.split(", ")) - {""} <= {"propext", "Quot.sound", "Classical.choice"}, name


if __name__ == "__main__":
    main()
