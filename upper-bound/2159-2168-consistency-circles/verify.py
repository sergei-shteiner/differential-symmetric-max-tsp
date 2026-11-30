"""Check the expansion certificate, parity graph and weighted tour bound."""

from pathlib import Path
import os
import subprocess
import sys
import tempfile

import verify_expansion


def main(extra_modules=()):
    verify_expansion.main()
    here = Path(__file__).resolve().parent
    upper = here.parent
    graph = upper / "1566361-1572864-parity-graph"
    parity = upper / "4699111-4718592-parity-graph"
    sys.path.insert(0, str(graph))
    from verify_graph import check_graph
    print("Rechecking the predecessor graph and its binary ceiling.", flush=True)
    check_graph()

    modules = [
        upper / "2449-2454-wheel" / "HybridRounding.lean",
        parity / "vector_decoder.lean",
        parity / "vector_label.lean",
        graph / "parity_graph.lean",
        here / "weighted_transfer.lean",
        here / "source_moments.lean",
        *extra_modules,
    ]
    with tempfile.TemporaryDirectory(prefix="tsp-consistency-") as build:
        env = dict(os.environ, LEAN_PATH=build)
        for module in modules:
            output = Path(build) / module.with_suffix(".olean").name
            subprocess.run(["lean", "-o", str(output), str(module)], cwd=module.parent,
                           env=env, check=True)
            print(f"Lean checked {module.stem}.", flush=True)


if __name__ == "__main__":
    main()
