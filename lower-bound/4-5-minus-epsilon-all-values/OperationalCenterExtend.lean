import OperationalCenterPathPrice

/-! Extend one candidate in the residual negative-cycle search. The
machine recovers the first repeated vertex, closes the walk, evaluates
its cost, and returns the same cycle witness or surviving suffix. -/
namespace OperationalCenterExtend
open OperationalTrace (Within)
open RationalBitPreparation (Word)
open CenterBitReaders (Cells nodeEq nodeRead)
open CenterBitDistances (zero lessEq)
open CenterBitScan (splitAtVertex pathPrice extendOnce Outcome)
open OperationalCenterPathPrice (Vertex)

private def equality : Vertex → Vertex → OperationalCenterLookup.EqState
  | .inl a,.inl b | .inr a,.inr b => .test a b
  | _,_ => .done false

private theorem equalTrace (a b : Vertex) :
    Within OperationalCenterLookup.eqStep (equality a b) (.done (nodeEq id a b).1) (nodeEq id a b).2 := by
  cases a <;> cases b
  case inl.inl u v | inr.inr u v =>
    exact (OperationalCenterLookup.eq_steps u v).mono (by simp [nodeEq])
  case inl.inr | inr.inl => exact (Within.refl _).mono (by simp [nodeEq])

abbrev SplitResult := Option (List Vertex × List Vertex)
inductive Split where
  | scan (u : Vertex) (xs rev : List Vertex)
  | eq (u v : Vertex) (vs rev : List Vertex) (sub : OperationalCenterLookup.EqState)
  | emit (rev out post : List Vertex)
  | done (result : SplitResult)

def splitStep : Split → Split
  | .scan _ [] _ => .done none
  | .scan u (v::vs) rev => .eq u v vs rev (equality u v)
  | .eq _ _ post rev (.done true) => .emit rev [] post
  | .eq u v vs rev (.done false) => .scan u vs (v::rev)
  | .eq u v vs rev sub => .eq u v vs rev (OperationalCenterLookup.eqStep sub)
  | .emit [] out post => .done (some (out,post))
  | .emit (v::vs) out post => .emit vs (v::out) post
  | .done result => .done result

private theorem emitTrace (r x y : List Vertex) :
    Within splitStep (.emit r x y) (.done (some (r.reverse++x,y))) (r.length+1) := by
  induction r generalizing x with
  | nil => exact Within.single _
  | cons a r ih =>
    have t := (Within.single (step := splitStep) (.emit (a::r) x y)).seq (ih (a::x))
    simpa [List.append_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using t

private theorem splitTrace (u : Vertex) (xs rev : List Vertex) :
    let ref := splitAtVertex (nodeEq id) u xs
    Within splitStep (.scan u xs rev) (.done (ref.1.map (fun p => (rev.reverse++p.1,p.2))))
      (3*ref.2+rev.length+1) := by
  induction xs generalizing rev with
  | nil => exact (Within.single _).mono (by simp [splitAtVertex])
  | cons v vs ih =>
    have eq := Within.lift (outer := splitStep) (Split.eq u v vs rev)
      (fun s => by cases s with
        | test _ _ => exact Or.inl rfl
        | done _ => exact Or.inr rfl)
      (equalTrace u v)
    have test := (Within.single (step := splitStep) (.scan u (v::vs) rev)).seq eq
    cases h : (nodeEq id u v).1 with
    | true =>
      rw [h] at test
      have result := (test.seq (Within.single (step := splitStep) (.eq u v vs rev (.done true)))).seq
        (emitTrace rev [] vs)
      simp only [splitAtVertex,h,if_true,Option.map_some]
      exact result.mono (by omega)
    | false =>
      rw [h] at test
      have result := (test.seq (Within.single (step := splitStep) (.eq u v vs rev (.done false)))).seq
        (ih (v::rev))
      simp [splitAtVertex,h,Option.map_map,List.append_assoc,Function.comp_def] at result ⊢
      exact result.mono (by omega)

theorem split_steps (u : Vertex) (xs : List Vertex) :
    let ref := splitAtVertex (nodeEq id) u xs
    Within splitStep (.scan u xs []) (.done ref.1) (3*ref.2+1) := by
  have t := splitTrace u xs []
  simpa using t

structure Cycle where
  table : Cells
  u : Vertex
  pre : List Vertex
  post : List Vertex

inductive State where
  | split (table : Cells) (u v : Vertex) (tail : List Vertex) (sub : Split)
  | reverse (c : Cycle) (pre rev : List Vertex)
  | close (c : Cycle) (rev out : List Vertex)
  | price (c : Cycle) (sub : OperationalCenterPathPrice.State)
  | decideCost (c : Cycle) (sub : OperationalTourWinner.State)
  | done (result : Outcome Vertex)

def start (t : Cells) (u v : Vertex) (tail : List Vertex) : State :=
  .split t u v tail (.scan u (v::tail) [])

def step : State → State
  | .split _ _ v tail (.done none) => .done (.ok (v::tail))
  | .split t u _ _ (.done (some (pre,post))) => .reverse ⟨t,u,pre,post⟩ pre []
  | .split t u v tail sub => .split t u v tail (splitStep sub)
  | .reverse c [] rev => .close c rev [c.u]
  | .reverse c (v::vs) rev => .reverse c vs (v::rev)
  | .close c [] out => .price c (OperationalCenterPathPrice.start c.table c.u out)
  | .close c (v::vs) out => .close c vs (v::out)
  | .price c (.done z) => .decideCost c (.less zero z,[])
  | .price c sub => .price c (OperationalCenterPathPrice.step sub)
  | .decideCost c (.flag b,[]) => .done (if b then .ok c.post else .error (c.u,c.pre))
  | .decideCost c sub => .decideCost c (OperationalTourWinner.step sub)
  | .done result => .done result

private theorem closeTrace (c : Cycle) (rev out : List Vertex) :
    Within step (.close c rev out) (.price c (OperationalCenterPathPrice.start c.table c.u (rev.reverse++out)))
      (rev.length+1) := by
  induction rev generalizing out with
  | nil => exact Within.single _
  | cons a xs ih =>
    have t := (Within.single (step := step) (.close c (a::xs) out)).seq (ih (a::out))
    simpa [List.append_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using t

private theorem reverseTrace (c : Cycle) (xs rev : List Vertex) :
    Within step (.reverse c xs rev) (.price c (OperationalCenterPathPrice.start c.table c.u (rev.reverse++xs++[c.u])))
      (2*xs.length+rev.length+2) := by
  induction xs generalizing rev with
  | nil =>
    have t := (Within.single (step := step) (.reverse c [] rev)).seq (closeTrace c rev [c.u])
    simpa [Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using t
  | cons x xs ih =>
    have t := (Within.single (step := step) (.reverse c (x::xs) rev)).seq (ih (x::rev))
    simp [List.append_assoc] at t ⊢
    exact t.mono (by omega)

theorem extend_steps (t : Cells) (u v : Vertex) (tail : List Vertex) :
    let ref := extendOnce (nodeEq id) (nodeRead t id) u v tail
    Within step (start t u v tail) (.done ref.1) (4*ref.2) := by
  have split := Within.lift (outer := step) (State.split t u v tail)
    (fun s => by cases s <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (split_steps u (v::tail))
  cases h : (splitAtVertex (nodeEq id) u (v::tail)).1 with
  | none =>
    rw [h] at split
    have result := split.seq (Within.single (step := step) (.split t u v tail (.done none)))
    simp only [extendOnce,h]
    exact result.mono (by omega)
  | some p =>
    rcases p with ⟨pre,post⟩
    let c : Cycle := ⟨t,u,pre,post⟩
    let z := pathPrice (nodeRead t id) u (pre++[u])
    rw [h] at split
    have first := (split.seq (Within.single (step := step) (.split t u v tail (.done (some (pre,post)))))).seq
      (reverseTrace c pre [])
    have price := Within.lift (outer := step) (State.price c)
      (fun s => by cases s <;> first | exact Or.inl rfl | exact Or.inr rfl)
      (OperationalCenterPathPrice.price_steps t u (pre++[u]))
    have cmp := Within.lift (outer := step) (State.decideCost c)
      (fun s => by
        obtain ⟨ctrl,k⟩ := s; cases ctrl <;> try exact Or.inl rfl
        case flag z => cases k <;> cases z <;> first | exact Or.inl rfl | exact Or.inr rfl)
      (OperationalTourWinner.less_steps zero z.1 [])
    have path := (first.seq price).seq (Within.single (step := step) (.price c (.done z.1)))
    have out := (path.seq cmp).seq (Within.single (step := step) (.decideCost c (.flag (lessEq zero z.1).1,[])))
    simp only [extendOnce,h]
    apply out.mono
    dsimp only [z,List.length_nil]; omega
end OperationalCenterExtend
#print axioms OperationalCenterExtend.extend_steps
