import OrdinaryTriangleQuotient
import OrdinaryRainbowTriangleSwap
import OrdinaryTightRainbowExternal

/-! Greedy five-colouring of external physical edge occurrences after
projection to their blocks. Colours are linear forests of the quotient;
parallel copies are distinct and require no simplification. -/
namespace OrdinaryExteriorLinearPalette
open OrdinaryColors OrdinaryTriangleQuotient Finset
open OrdinaryTightRainbowExternal (links)
open private fits extend from OrdinaryTriangleQuotient
open scoped BigOperators
abbrev Tags := List (Fin 5 × Edge)

/-- Total existing degree, in one colour, of the endpoints of the next
projected edge. One traversal of the previous tagged occurrences suffices. -/
def pressure (p : Edge → Edge) (a : Edge) : Tags → Fin 5 → Nat
  | [],_ => 0
  | (j,e)::ts,i => (if j=i then incidence a.1 (p e)+incidence a.2 (p e) else 0)+pressure p a ts i

private def probe (p : Edge → Edge) (a : Edge) (ts : Tags) : List (Fin 5) → Fin 5 × Nat
  | [] => (0,0)
  | i::is => if pressure p a ts i≤1 then (i,ts.length) else
      let next := probe p a ts is
      (next.1,ts.length+next.2)

/-- Physical edge tags, together with the number of occurrences visited by
all pressure tests. A projection `p` is evaluated on individual occurrences. -/
def paint (p : Edge → Edge) : List Edge → Tags × Nat
  | [] => ([],0)
  | e::es =>
    let last := paint p es
    let chosen := probe p (p e) last.1 (List.finRange 5)
    ((chosen.1,e)::last.1,last.2+chosen.2)

def color (p : Edge → Edge) (es : List Edge) (i : Fin 5) := links (paint p es).1 i

private theorem exact_tags (p : Edge → Edge) (es : List Edge) : (paint p es).1.map Prod.snd=es := by
  induction es with
  | nil => rfl
  | cons e es ih => exact congrArg (e::·) ih

/-- Physical edge order and individually distinguishable occurrences are retained. -/
theorem color_sublist (p : Edge → Edge) (es : List Edge) (i : Fin 5) : (color p es i).Sublist es := by
  have sub := (List.filter_sublist (l:=(paint p es).1) (p:=fun t => decide (t.1=i))).map Prod.snd
  rw [exact_tags] at sub
  exact sub

/-- If the external physical occurrences have distinct city endpoints,
the two incidences of a block in one colour cannot compete for one city. -/
theorem distinct_ports (p : Edge → Edge) (es : List Edge) (nd : (endpoints es).Nodup) (i : Fin 5) :
    (endpoints (color p es i)).Nodup :=
  (OrdinaryRainbowTriangleSwap.sub_ends (color_sublist p es i)).nodup nd

private theorem pressure_at (p : Edge → Edge) (a : Edge) (ts : Tags) (i : Fin 5) :
    pressure p a ts i=degree a.1 ((links ts i).map p)+degree a.2 ((links ts i).map p) := by
  induction ts with
  | nil => rfl
  | cons x ts ih =>
    obtain ⟨j,e⟩ := x
    by_cases h : j=i <;> simp [pressure,links,List.filter_cons,h,degree] at ih ⊢ <;> omega

private theorem total (p : Edge → Edge) (a : Edge) (ts : Tags) :
    ∑i,pressure p a ts i=degree a.1 ((ts.map Prod.snd).map p)+degree a.2 ((ts.map Prod.snd).map p) := by
  induction ts with
  | nil => simp [pressure,degree]
  | cons x ts ih =>
    obtain ⟨j,e⟩ := x
    simp only [pressure,Finset.sum_add_distrib,List.map_cons,degree,ih]
    rw [Finset.sum_ite_eq]
    simp; omega

private theorem chosen_valid (p : Edge → Edge) (a : Edge) (ts : Tags) (is : List (Fin 5))
    (ok : ∃i∈is,pressure p a ts i≤1) : pressure p a ts (probe p a ts is).1≤1 := by
  induction is with
  | nil => simp at ok
  | cons i is ih =>
    by_cases good : pressure p a ts i≤1
    · simpa only [probe,if_pos good] using good
    · obtain ⟨j,hj,b⟩ := ok
      simp only [probe,if_neg good]
      apply ih
      exact ⟨j,(List.mem_cons.mp hj).resolve_left (fun eq => good (eq ▸ b)),b⟩

/-- Every physical occurrence appears in exactly one colour. Each projected
colour has maximum degree two and can be peeled in the returned list order.
This includes loopless nonbipartite quotients and parallel edges. -/
theorem correct (p : Edge → Edge) (es : List Edge) (loopless : ∀e∈es,(p e).1 ≠ (p e).2)
    (bounded : ∀v,degree v (es.map p)≤5) :
    ((List.finRange 5).flatMap (color p es)).Perm es ∧ ∀i,OrderedForest ((color p es i).map p) := by
  constructor
  · have bill := OrdinaryTightRainbowExternal.partition (paint p es).1
    rw [exact_tags] at bill
    exact bill
  · induction es with
    | nil =>
      intro i
      exact ⟨⟨fun _ => Nat.zero_le _,fun xs sub ne => False.elim (ne (List.sublist_nil.mp sub))⟩,.nil⟩
    | cons e es ih =>
      have tail (v : Nat) : degree v (es.map p)≤5 := by
        have lim := bounded v; simp only [List.map_cons,degree] at lim; omega
      have prior := ih (fun f hf => loopless f (.tail _ hf)) tail
      let a := p e
      let ts := (paint p es).1
      have uv : a.1≠a.2 := loopless e (.head _)
      have remaining (v : Nat) (hv : 0 < incidence v a) : degree v (es.map p)≤4 := by
        have lim := bounded v
        change incidence v a+degree v (es.map p)≤5 at lim
        omega
      have both := Nat.add_le_add (remaining a.1 (by simp [incidence])) (remaining a.2 (by simp [incidence]))
      have all := total p a ts
      rw [show ts.map Prod.snd=es from exact_tags ..] at all
      have candidate : ∃i∈List.finRange 5,pressure p a ts i≤1 := by
        by_contra absent
        have bad (i : Fin 5) (_ : i∈univ) : 2≤pressure p a ts i := by
          by_contra small
          exact absent ⟨i,List.mem_finRange i,by omega⟩
        have sum := Finset.sum_le_sum bad
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
        omega
      let j := (probe p a ts (List.finRange 5)).1
      have ok : pressure p a ts j≤1 := chosen_valid p a ts _ candidate
      rw [pressure_at] at ok
      intro i
      change OrderedForest ((links ((j,e)::ts) i).map p)
      by_cases ji : j=i
      · subst i
        have yes : links ((j,e)::ts) j=e::links ts j := by simp [links]
        rw [yes,List.map_cons]
        apply extend (prior j) uv
        change fits (degree a.1 ((links ts j).map p)) (degree a.2 ((links ts j).map p))
        unfold fits; omega
      · have no : links ((j,e)::ts) i=links ts i := by simp [links,ji]
        rw [no]; exact prior i

private theorem probe_scans (p : Edge → Edge) (a : Edge) (ts : Tags) (is : List (Fin 5)) :
    (probe p a ts is).2 ≤ is.length*ts.length := by
  induction is with
  | nil => simp [probe]
  | cons i is ih => simp only [probe,List.length_cons,Nat.succ_mul]; split <;> simp only <;> omega

/-- At most five passes over the previously coloured occurrences per
insertion. This also bounds the order of growth of the list-length work. -/
theorem scan_bound (p : Edge → Edge) (es : List Edge) : 2*(paint p es).2≤5*es.length*(es.length-1) := by
  induction es with
  | nil => exact Nat.le_refl 0
  | cons e es ih =>
    have size : (paint p es).1.length=es.length := by simpa using congrArg List.length (exact_tags p es)
    have visits := probe_scans p (p e) (paint p es).1 (List.finRange 5)
    rw [List.length_finRange,size] at visits
    have step : 5*es.length*(es.length-1)+10*es.length=5*(es.length+1)*es.length := by
      cases es.length with
      | zero => rfl
      | succ k => simp only [Nat.succ_sub_one,Nat.succ_eq_add_one,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]; omega
    simp only [paint,List.length_cons,Nat.add_sub_cancel]
    omega

end OrdinaryExteriorLinearPalette
#print axioms OrdinaryExteriorLinearPalette.correct
#print axioms OrdinaryExteriorLinearPalette.scan_bound
