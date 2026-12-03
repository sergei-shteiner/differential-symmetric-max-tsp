import OrdinaryExchangeEight
import OrdinarySquareSwitch
import OrdinaryCoverGraph

/-! Concrete witnesses for the square subcase in Section 9 of arXiv
1512.09236v2 (second case with two exterior edges at u, zero at w, item 7).
The matching contains uv,wz; two identical square gadgets use a tied optimum
of the unit-weight instance. This records the precise hypotheses and output
of that one written subcase. Other tie choices or exchanges can behave
differently, as `OrdinarySquareSwitch.repaired` demonstrates. -/
namespace OrdinaryExchangeReach
open OrdinaryColors OrdinaryCoverGadgets OrdinaryCoverGraph OrdinaryCoverAssembly PathSplice
open OrdinarySquareSwitch

/-- The selected city half-edges are v--uv, w--wz, w--uw and z--vz.
The two splitting ports of the unused side uz are matched to one another.
The square's central q is adjacent to p_w and p_z. -/
def state : State := {
  out := fun p => decide (p ∈ [1,4,9,11])
  mate := fun e => e == 3
  aux := fun p => decide (p ∈ [0,2,3,5,8,10])
  hub := fun i => decide (i ∈ [2,3]) }

private def terminals := (slots .square).filter state.out
private def citiesAtHalves := terminals.map (owner .square)

/-- The certificate checks the actual named gadget edges at every splitting,
auxiliary and city vertex. The original city degrees shown here are their
contribution from this gadget only, in order u,v,w,z. -/
theorem square_b_matching : check .square state = true ∧ citiesAtHalves = [1,2,2,3] ∧
    (∀ v : Fin 4, load (OrdinaryCoverGraph.graph .square) (pick .square state) (.inl v) =
      ([0,1,2,1] : List Nat)[v.val]!) ∧
    (∀ v : Fin 18, load (OrdinaryCoverGraph.graph .square) (pick .square state) (.inr v) =
      auxDemand .square v) := by decide

/-- The whole edges of the relaxed cover, oriented as the two vertex-disjoint
paths A.v -> B.u -> A.z and B.v -> A.u -> B.z. -/
def directed : List (Nat×Nat) := [(1,4),(4,3),(5,0),(0,7)]
private def undirect (e : Nat×Nat) := edge e.1 e.2

private def groupHalves (offset : Nat) := citiesAtHalves.map (offset+·)

private def relaxedOwners := endpoints (directed.map undirect) ++ groupHalves 0 ++ groupHalves 4

theorem city_loads : relaxedOwners.Perm (List.range 8 ++ List.range 8) ∧
    (directed.map undirect).Perm outside ∧ (endpoints matching).Perm (List.range 8) ∧
    (endpoints rims).Perm (List.range 8 ++ List.range 8) := by decide

/-- On constant weights one, every incumbent 2-cover has the same objective,
including covers with half-edges. A whole edge contributes two city incidences
and a half edge contributes one. The objective here uses doubled units. -/
theorem constant_cover_score (full : List Edge) (owners : List Nat)
    (two_per_city : (endpoints full ++ owners).Perm (List.range 8 ++ List.range 8)) :
    2*full.length+owners.length=16 := by
  have len : (endpoints full).length = 2*full.length := by
    clear two_per_city
    induction full with
    | nil => rfl
    | cons e es ih =>
      change (endpoints es).length+2 = 2*(es.length+1)
      rw [ih]; omega
  have total := two_per_city.length_eq
  simp only [List.length_append,List.length_range,len] at total
  omega

private def splitName (offset p : Nat) := 8+offset+(match p/2 with | 0 => 0 | 2 => 1 | 4 => 2 | _ => 3)
private def halfEdges (offset : Nat) := terminals.map (fun p =>
  edge (offset+owner .square p) (splitName offset p))

/-- The actual selected half-edges are included all the way to their distinct
splitting vertices 8 through 15. All components of the relaxed cover are
paths, so the set S of odd cycle components in Section 9 is empty and the
empty matching M_d saturates it. -/
def relaxedPaths : Forest := [
  .chain 8 [1,4,3] 11, .chain 9 [2] 10,
  .chain 12 [5,0,7] 15, .chain 13 [6] 14]

theorem no_cycle_components : (cities relaxedPaths).Perm (List.range 16) ∧
    (classEdges relaxedPaths).Perm (outside ++ halfEdges 0 ++ halfEdges 4) := by decide

private def first := [1,4]  -- uv at v, wz at w
private def second := [9,11] -- uw at w, vz at z
private def asWhole (offset : Nat) (p : Nat) :=
  let (i,j) := (edges .square)[p/2]!
  edge (offset+i) (offset+j)

/-- Z₁ contains uv,wz and Z₂ contains uw,vz in each square. Their selected
half-ports lie at v,w and w,z, respectively, and no selected half is at u.
Each part has equal weight two in the unit-weight instance. -/
theorem rounded : (first++second).Perm terminals ∧
    first.map (owner .square) = [1,2] ∧ second.map (owner .square) = [2,3] ∧
    first.length=second.length ∧
    (first.map (asWhole 0) ++ first.map (asWhole 4)).Perm matching := by decide

private def arcTrace := relaxedPaths.flatMap (fun p => p.vertices.zip p.vertices.tail)
private def other (p : Nat) :=
  let (i,j) := (edges .square)[p/2]!
  if p%2=0 then j else i

private def extendHalf (arcs : List (Nat×Nat)) (offset p : Nat) :=
  let i := offset + owner .square p
  let j := offset + other p
  if (i,splitName offset p) ∈ arcs then (i,j) else (j,i)

/-- The selected half-edges lift consistently to directed original edges.
Reversing the four actual half-edge paths also reverses every whole arc.
The indicated sets give the opposing orientations paired with Z₁ and Z₂. -/
theorem orientations :
    (arcTrace.filter (fun e => e.1 < 8 && e.2 < 8)).Perm directed ∧
    [0,4].all (fun offset => terminals.all (fun p =>
      (arcTrace.contains (offset+owner .square p,splitName offset p)) ||
      (arcTrace.contains (splitName offset p,offset+owner .square p)))) = true ∧
    (first.map (extendHalf arcTrace 0) ++ first.map (extendHalf arcTrace 4)) =
      [(0,1),(3,2),(4,5),(7,6)] ∧
    (second.map (extendHalf (arcTrace.map Prod.swap) 0) ++
      second.map (extendHalf (arcTrace.map Prod.swap) 4)) = [(0,2),(1,3),(4,6),(5,7)] := by decide

private def row (es : List (Nat×Nat)) (v : Nat) :=
  ((es.map Prod.fst).count v,(es.map Prod.snd).count v)

/-- This is the actual outgoing-at-u choice in the stated subcase. -/
def selectedArcs := directed.filter (fun e => e.1==0 || e.1==4)

private def removed (offset : Nat) :=
  if offset ∈ selectedArcs.map Prod.snd then edge offset (offset+3)
  else edge (offset+1) (offset+2)

def resulting := removeOnce (rims ++ rims ++ matching) [removed 0,removed 4] ++ selectedArcs.map undirect

/-- Each square has (outgoing,incoming) counts (1,1),(1,0),(0,0),(0,1)
at u,v,w,z. The selected incoming edge is at z rather than u in both
squares. The rule therefore deletes vw twice, once in each square. -/
theorem section9_case :
    ([0,1,2,3].map (row directed) = [(1,1),(1,0),(0,0),(0,1)]) ∧
    ([4,5,6,7].map (row directed) = [(1,1),(1,0),(0,0),(0,1)]) ∧
    (selectedArcs.map undirect).Perm exchangeIn ∧ [removed 0,removed 4]=[(1,2),(5,6)] ∧
    resulting.Perm OrdinaryExchangeEight.graph := by decide

/-- G₂′ for the same branch does have a path-2-colouring. The obstruction
for this choice is already present in G₁′. -/
theorem second_graph :
    let a : Forest := [.chain 0 [1,4,5,6] 7,.chain 2 [] 3]
    let b : Forest := [.chain 3 [2,1,0,5] 4,.chain 6 [] 7]
    (cities a).Perm (List.range 8) ∧ (cities b).Perm (List.range 8) ∧
    (classEdges a++classEdges b).Perm
      (removeOnce (outside ++ matching ++ matching) exchangeIn ++ [removed 0,removed 4]) := by decide

/-- Applying the stated subcase to those choices produces a multigraph
that cannot be decomposed into three path classes. -/
theorem written_exchange_obstruction (f g h : Forest)
    (cf : (cities f).Perm (List.range 8)) (cg : (cities g).Perm (List.range 8))
    (ch : (cities h).Perm (List.range 8)) : ¬ (classEdges f ++ classEdges g ++ classEdges h).Perm resulting :=
  fun hit => OrdinaryExchangeEight.no_path_three f g h cf cg ch (hit.trans section9_case.2.2.2.2)

end OrdinaryExchangeReach
#print axioms OrdinaryExchangeReach.square_b_matching
#print axioms OrdinaryExchangeReach.city_loads
#print axioms OrdinaryExchangeReach.constant_cover_score
#print axioms OrdinaryExchangeReach.no_cycle_components
#print axioms OrdinaryExchangeReach.rounded
#print axioms OrdinaryExchangeReach.orientations
#print axioms OrdinaryExchangeReach.section9_case
#print axioms OrdinaryExchangeReach.second_graph
#print axioms OrdinaryExchangeReach.written_exchange_obstruction
