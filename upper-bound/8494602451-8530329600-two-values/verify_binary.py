"""Verify the 252-contact graph, its witnesses, the circle bound and the Lean proofs."""
from collections import defaultdict
from fractions import Fraction
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import subprocess


HERE = Path(__file__).resolve().parent
UPPER = HERE.parent
OLD = UPPER / "130686684449-131235840000-two-values"
BASE = UPPER / "14520871599-14581760000-two-values"
GRAPH_MODULES = [HERE / name for name in
                 ("cross_kernel.lean", "CrossWordMass.lean", "CrossWordStripes.lean", "CrossWordWitness.lean")]


def load(name, path):
    spec = spec_from_file_location(name, path)
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def read_edges(path):
    return [tuple(map(int, row.split())) for row in path.read_text().splitlines()]


def check_origin():
    original = read_edges(OLD / "parity_edges.txt")
    assert len(original) == 126 and max(max(u,v) for u,v,_ in original) == 41
    images = [0,8,12,4,13,5,1,9,6,14,10,2,11,3,7,15]
    assert sorted(images)==list(range(16))
    assert all(images[i^j]==images[i]^images[j] for i in range(16) for j in range(16))
    merged = original + [(u+42, v+42, images[c]) for u,v,c in original]
    i,j = 58,126+99
    u,v,c = merged[i]
    x,y,d = merged[j]
    assert c == d
    merged[i],merged[j] = (u,y,c),(x,v,d)
    assert merged == read_edges(HERE / "parity_edges.txt")
    neighbors = defaultdict(set)
    for u,v,c in merged:
        neighbors[u].add(84+v)
        neighbors[84+v].add(u)
    assert all(len(adj)==3 for adj in neighbors.values())
    reached,pending = {0},[0]
    for u in pending:
        fresh = neighbors[u] - reached
        reached.update(fresh)
        pending.extend(fresh)
    assert len(reached)==168
    print('Verified the 252-edge connected graph from two copies and one switch.', flush=True)


def check_graph():
    shared = load('merged_shared_graph', BASE/'verify_record.py')
    check_origin()
    pins = shared.check_graph(HERE, 'cross_graph.lean', 'pin_witnesses.txt')
    witnesses = [tuple(map(int, row.split())) for row in (HERE/'pin_witnesses.txt').read_text().splitlines()]
    assert len(witnesses) == 2048
    assert sum(mask.bit_count() for mask, _ in witnesses) == 172032
    assert sum(chosen.bit_count() for _, chosen in witnesses) == 109834
    assert pins == Fraction(54917,258048)
    return pins


def audit_kernel(previous, modules, build, lean, env):
    previous(modules,build,lean,env)
    names=('compatible', 'independent', 'pin_moment', 'odd_moment', 'per_word_cap',
           'lane_bound', 'digit_mass_mod', 'digit_mass_exact')
    declarations = [f"CrossPinKernel.{n}" for n in names]
    declarations.extend(["CrossBinaryBound.ceiling", "CrossBinaryBound.no_case"])
    imports = [p.stem for p in GRAPH_MODULES] + ["cross_binary"]
    declarations.extend(["CrossPackedWordMass.bit_moments", "CrossPackedWordMass.per_word_bit_cap",
                         "CrossWordStripes.hub_odd", "CrossWordStripes.selected_is_odd",
                         "CrossWordStripes.no_selected_edge", "CrossWordWitness.wordwise_witness"])
    if any(p.stem == "cross_mixed" for p in modules):
        imports.append("cross_mixed")
        declarations.extend(["CrossMixedBound.ceiling", "CrossMixedBound.tour_no_bound",
                             "CrossMixedBound.positive_gap"])
    query = build / "CrossKernelAxioms.lean"
    query.write_text("".join(f"import {mod}\n" for mod in imports) +
                     "".join(f"#print axioms {name}\n" for name in declarations))
    report = subprocess.run([lean,str(query)],cwd=build,env=env,check=True,
                            capture_output=True,text=True).stdout
    assert all(f"'{name}'" in report for name in declarations)
    assert "Lean.ofReduceBool" not in report and "sorryAx" not in report
    print("Per-word counts and pin validity, numerical ceiling and conditional NO theorem passed the kernel audit.")


def main():
    if not __debug__:
        raise RuntimeError('Run with Python assertions enabled.')
    pins = check_graph()
    audit=load('merged_audit', UPPER/'362447675-364019712-three-values'/'verify_record.py')
    shared=load('merged_shared_proofs', BASE/'verify_record.py')
    wheel = load('cross_wheel', BASE/'verify_wheel.py')
    windows = load('cross_windows', UPPER/'90612209-91004928-three-values'/'verify_expansion.py')
    powers = load('cross_powers', UPPER/'679671907-682622976-three-values'/'verify_circles.py')
    circles = load('cross_circles', UPPER/'4247302199-4265164800-two-values'/'verify_circles.py')
    lam = circles.check(BASE/'expansion_certificate.txt', powers, windows, wheel)
    assert lam == Fraction(651,650)
    ceiling = 1-(pins+(Fraction(1,3)-pins)*(lam-1))/(16*(1+Fraction(61,28)))
    previous = Fraction(4247302199,4265164800)
    assert ceiling == Fraction(8494602451,8530329600)
    audit.compare(HERE,'cross_binary.lean',ceiling,previous,shared)
    shared.verify_lean(graph_dependencies=GRAPH_MODULES,
                       audit=lambda *args:audit_kernel(audit.audit_axioms,*args),
                       graph=HERE/'cross_graph.lean', binary_arithmetic=HERE/'cross_binary.lean')


if __name__=='__main__':
    main()
