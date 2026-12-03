import OrdinaryPhysicalSquareRing

/-! Minimum number of changes of the deleted perimeter side in a square
ring. A permission bit can freeze individual squares for the second graph.
The theorem concerns the first graph, for the supplied set of permissions. -/
namespace OrdinarySquareRingRepair
open OrdinarySquarePortObstruction OrdinaryExchangeSquares OrdinaryPhysicalSquareRing OrdinaryColors

private def halfTurn (x : Nat) := (x+2)%4
private def turnPort (x : V) : V := ⟨halfTurn x.val,Nat.mod_lt _ (by decide)⟩

/-- In the changed frame, the newly deleted side is again numbered 01.
The two external ports stay at the same physical cities. -/
def turn (r : Row) : Row := ⟨7,turnPort r.incoming,turnPort r.outgoing⟩

theorem turn_spec (r : Row) (h : rigid r=true) :
    admissible (turn r) ∧ rigid (turn r)=false ∧
    halfTurn (turn r).incoming.val=r.incoming.val ∧
    halfTurn (turn r).outgoing.val=r.outgoing.val ∧
    ((physical (turn r).profile).map (fun e => edge (halfTurn e.1) (halfTurn e.2))).Perm
      (edge 0 1 :: (physical r.profile).erase (edge 2 3)) := by
  have hit : r.profile=7 ∧ ((r.incoming=2 ∧ r.outgoing=3) ∨ (r.incoming=3 ∧ r.outgoing=2)) := by
    simpa [rigid] using h
  rcases r with ⟨p,x,y⟩
  obtain ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := hit <;> unfold admissible cap <;> decide

abbrev Mark := Row × Bool
def unlocked (r : Mark) := r.2 && rigid r.1
def available (rs : List Mark) := (rs.filter unlocked).length
def initial (rs : List Mark) := switchCount (rs.map Prod.fst)

inductive Plan : List Mark → List Row → Nat → Prop where
  | nil : Plan [] [] 0
  | keep {rs out k} (r : Mark) (p : Plan rs out k) : Plan (r::rs) (r.1::out) k
  | change {rs out k} (r : Mark) (permit : unlocked r=true) (p : Plan rs out k) :
      Plan (r::rs) (turn r.1::out) (k+1)

private theorem switch_cons (r : Row) (rs : List Row) :
    switchCount (r::rs)=switchCount rs + (if rigid r then 0 else 1) := by
  cases h : rigid r <;> simp [switchCount,h]

private theorem initial_cons (r : Mark) (rs : List Mark) :
    initial (r::rs)=initial rs + (if rigid r.1 then 0 else 1) := by
  exact switch_cons _ _

private theorem available_cons (r : Mark) (rs : List Mark) :
    available (r::rs)=available rs + (if unlocked r then 1 else 0) := by
  cases h : unlocked r <;> simp [available,h]

private theorem rigid_of_unlocked (r : Mark) (h : unlocked r=true) : rigid r.1=true := by
  have both : r.2=true ∧ rigid r.1=true := by simpa [unlocked] using h
  exact both.2

theorem plan_spec {rs out k} (p : Plan rs out k) :
    switchCount out=initial rs+k ∧ k≤available rs ∧
    ((∀ r∈rs,admissible r.1) → ∀ r∈out,admissible r) := by
  induction p with
  | nil => exact ⟨rfl,by decide,by simp⟩
  | keep r _ ih =>
    rw [initial_cons,available_cons,switch_cons]
    refine ⟨by omega,by omega,?_⟩
    intro ok t ht
    rcases List.mem_cons.mp ht with rfl|hs
    · exact ok r (List.mem_cons_self ..)
    · exact ih.2.2 (fun z hz => ok z (List.mem_cons_of_mem _ hz)) t hs
  | change r h _ ih =>
    have hg := rigid_of_unlocked r h
    obtain ⟨okTurn,nrig,_⟩ := turn_spec r.1 hg
    rw [initial_cons,available_cons,switch_cons,h,hg,nrig]
    simp only [if_false,Bool.false_eq_true,if_true]
    refine ⟨by omega,by omega,?_⟩
    intro ok t ht
    rcases List.mem_cons.mp ht with rfl|hs
    · exact okTurn
    · exact ih.2.2 (fun z hz => ok z (List.mem_cons_of_mem _ hz)) t hs

/-- One pass changes the first k eligible squares, or all if fewer exist. -/
def repair : Nat → List Mark → List Row
  | _, [] => []
  | 0, r::rs => r.1 :: repair 0 rs
  | k+1, r::rs =>
      if unlocked r then turn r.1 :: repair k rs else r.1 :: repair (k+1) rs

theorem repair_plan (rs : List Mark) (k : Nat) (enough : k≤available rs) :
    Plan rs (repair k rs) k := by
  induction rs generalizing k with
  | nil =>
    obtain rfl : k=0 := by simpa [available] using enough
    exact .nil
  | cons r rs ih =>
    rw [available_cons] at enough
    cases k with
    | zero => exact .keep r (ih 0 (Nat.zero_le _))
    | succ k =>
      cases h : unlocked r
      · simp only [h,Bool.false_eq_true,if_false,Nat.add_zero] at enough
        simpa [repair,h] using Plan.keep r (ih _ enough)
      · simp only [h,if_true] at enough
        simpa [repair,h] using Plan.change r h (ih k (by omega))

def Colorable (rs : List Row) := ∃ a cs fs k, Physical a rs cs fs a k ∧ 0<k

/-- A feasible choice exists exactly when already switchable and permitted
rigid squares together number at least two. The minimum number of changed
rows is 2 minus the initially switchable count, truncated at zero. -/
theorem minimum (rs : List Mark) (ok : ∀ r∈rs,admissible r.1) :
    ((∃ out k, Plan rs out k ∧ Colorable out) ↔ 2≤initial rs+available rs) ∧
    (2≤initial rs+available rs →
      let k := 2-initial rs
      Plan rs (repair k rs) k ∧ Colorable (repair k rs) ∧
      ∀ out j, Plan rs out j → Colorable out → k≤j) := by
  have cost {out j} (p : Plan rs out j) (color : Colorable out) : 2≤initial rs+j := by
    have facts := plan_spec p
    simpa only [←facts.1] using (physical_ring_iff out (facts.2.2 ok)).mp color
  have solves (supply : 2≤initial rs+available rs) :
      let k := 2-initial rs
      Plan rs (repair k rs) k ∧ Colorable (repair k rs) := by
    let k := 2-initial rs
    have p := repair_plan rs k (by dsimp [k]; omega)
    have facts := plan_spec p
    refine ⟨p,(physical_ring_iff _ (facts.2.2 ok)).mpr ?_⟩
    rw [facts.1]; dsimp [k]; omega
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨out,j,p,c⟩
    exact (cost p c).trans (Nat.add_le_add_left (plan_spec p).2.1 _)
  · intro h
    exact ⟨_,_,(solves h).1,(solves h).2⟩
  · intro h
    exact ⟨(solves h).1,(solves h).2,fun _ _ p c => by have := cost p c; omega⟩

end OrdinarySquareRingRepair
#print axioms OrdinarySquareRingRepair.turn_spec
#print axioms OrdinarySquareRingRepair.repair_plan
#print axioms OrdinarySquareRingRepair.minimum
