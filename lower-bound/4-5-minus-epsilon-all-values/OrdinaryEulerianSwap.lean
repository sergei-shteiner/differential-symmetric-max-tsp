import OrdinaryInitialOptimizationFactor
import OrdinaryTieRestriction
import OrdinaryKiteFree
import Mathlib.Data.List.Perm.Subperm

/-! A degree-preserving exchange between a maximum cycle cover and a maximum
perfect matching ties the exchanged edge lists. Deterministic isolation
therefore forbids any nonempty exchange whose incoming edges are new. -/
namespace OrdinaryEulerianSwap
open OrdinaryColors OrdinaryKiteFree OrdinaryTieBreaking OrdinaryInitialOptimization PathSplice TourAlgorithm

private theorem remainder {α : Type*} {part all : List α} (nd : part.Nodup) (sub : part ⊆ all) :
    ∃ rest, all.Perm (part ++ rest) := by
  obtain ⟨mid,hm,sublist⟩ := List.subperm_iff.mp (nd.subperm sub)
  obtain ⟨rest,p⟩ := sublist.exists_perm_append
  exact ⟨rest,hm.symm.trans p⟩

theorem score_cycles (w : Weights) (sym : ∀ i j, w i j = w j i) (cs : List (List Nat)) :
    coverValue w cs = edgeWeight w (cs.flatMap circuit) := by
  have step (a z : Nat) (xs : List Nat) : walk w a xs z = edgeWeight w (walkEdges a xs z) := by
    induction xs generalizing a with
    | nil => simp [walk,walkEdges,edgeWeight,total,edge_score w sym]
    | cons b xs ih =>
      change w a b + walk w b xs z = w (edge a b).1 (edge a b).2 + edgeWeight w (walkEdges b xs z)
      rw [ih,edge_score w sym]
  have cyc (s : List Nat) : cycleCost w s = edgeWeight w (circuit s) := by
    cases s with | nil => rfl | cons a xs => exact step a a xs
  induction cs with
  | nil => rfl
  | cons s cs ih =>
    change cycleCost w s + coverValue w cs = edgeWeight w (circuit s ++ cs.flatMap circuit)
    exact (congrArg₂ (·+·) (cyc _) ih).trans (total_append _ _ _).symm

private theorem at_endpoint {es : List Edge} {e : Edge} (he : e ∈ es) :
    e.2 ∈ endpoints es := List.mem_flatMap.mpr ⟨e,he,by simp⟩

/-- An equal-degree replacement of rim edges by fresh ordinary edges is a
feasible cycle cover. On separated input every genuine replacement is
strictly worse. Its application does not depend on which second optimizer
supplies the competing edges. -/
theorem cover_exchange_lt {n : Nat} (w : Weights) (sym : ∀ i j, w i j = w j i)
    (sep : Separated n w) (cs : List (List Nat)) (B R : List Edge)
    (cover : MaximumCover w (List.range n) cs) (nonempty : B ≠ [])
    (blueStrict : ∀ e ∈ B, e.1 < e.2) (blueND : B.Nodup)
    (redSub : R ⊆ cs.flatMap circuit) (redND : R.Nodup)
    (balance : (endpoints R).Perm (endpoints B)) (offCover : ∀ e ∈ B, e ∉ cs.flatMap circuit) :
    edgeWeight w B < edgeWeight w R := by
  let C := cs.flatMap circuit
  obtain ⟨cr,coverSplit⟩ := remainder redND redSub
  change C.Perm (R++cr) at coverSplit
  obtain ⟨strict,simple⟩ := cover_simple cs cover.1 cover.2.1
  have restSub (e : Edge) (h : e ∈ cr) : e ∈ C := coverSplit.mem_iff.mpr (List.mem_append_right _ h)
  have simpleRest := (List.nodup_append.mp (coverSplit.nodup_iff.mp simple)).2.1
  have newSimple : (B++cr).Nodup := blueND.append simpleRest
    (List.disjoint_left.mpr (fun x hx hy => offCover x hx (restSub x hy)))
  have newStrict (e : Edge) (he : e ∈ B++cr) : e.1 < e.2 := by
    obtain hb|hr := List.mem_append.mp he
    · exact blueStrict e hb
    · exact strict e (restSub e hr)
  have endsCon {xs ys : List Edge} (p : xs.Perm ys) : (endpoints xs).Perm (endpoints ys) :=
    p.flatMap_right _
  have exchange (X Y rest : List Edge) (p : (endpoints X).Perm (endpoints Y)) :
      (endpoints (X++rest)).Perm (endpoints (Y++rest)) := by
    simpa [endpoints] using p.append_right (endpoints rest)
  have cCities := (exchange B R cr balance.symm).trans (endsCon coverSplit.symm)
  have newDeg (x : Nat) : (endpoints (B++cr)).count x = 2*(List.range n).count x := by
    rw [cCities.count_eq]
    change (endpoints (cs.flatMap circuit)).count x = _
    rw [cover_incidence,cover.1.count_eq]
  obtain ⟨edges,nodes,lens⟩ := circuits_spec (B++cr) (List.range n) newStrict newSimple newDeg
  have cmpC := cover.2.2 _ nodes lens
  rw [score_cycles w sym,score_cycles w sym] at cmpC
  have edgeScore {x y : List Edge} (eq : x.Perm y) : edgeWeight w x = edgeWeight w y := total_perm _ eq
  have add (x y : List Edge) : edgeWeight w (x++y) = edgeWeight w x + edgeWeight w y := total_append _ _ _
  rw [edgeScore edges,edgeScore coverSplit,add,add] at cmpC
  by_contra! no
  have cityR (x) (hx : x ∈ endpoints R) : x < n := by
    have occ : x ∈ endpoints C := (endsCon coverSplit).mem_iff.mpr (by simpa [endpoints] using List.mem_append_left (endpoints cr) hx)
    have pos := List.count_pos_iff.mpr occ
    change 0 < (endpoints (cs.flatMap circuit)).count x at pos
    rw [cover_incidence,cover.1.count_eq] at pos
    exact List.mem_range.mp (List.count_pos_iff.mp (by omega))
  have same := OrdinaryTieRestriction.equal_bags w sep B R blueND redND
    (fun e he => ⟨(blueStrict e he).le, cityR _ (balance.mem_iff.mpr (at_endpoint he))⟩)
    (fun e he => ⟨(strict _ (redSub he)).le,cityR _ (at_endpoint he)⟩) (by omega)
  cases B with
  | nil => exact nonempty rfl
  | cons b bs =>
    have hb := List.mem_cons_self b bs
    exact offCover b hb (redSub (same.mem_iff.mp hb))

/-- If the removed and inserted edge lists consume the same endpoints,
swapping them preserves the constraints of both initial optimizers. The
first list consists entirely of edges absent from the optimal cover. -/
theorem excludes {n : Nat} (w : Weights) (sym : ∀ i j, w i j = w j i) (sep : Separated n w)
    (cs : List (List Nat)) (m B R : List Edge)
    (cover : MaximumCover w (List.range n) cs)
    (perfect : (endpoints m).Perm (List.range n)) (normM : ∀ e ∈ m, e.1 ≤ e.2)
    (maxM : ∀ z, (endpoints z).Perm (List.range n) → edgeWeight w z ≤ edgeWeight w m)
    (nonempty : B ≠ []) (blueSub : B ⊆ m) (blueND : B.Nodup)
    (redSub : R ⊆ cs.flatMap circuit) (redND : R.Nodup)
    (balance : (endpoints R).Perm (endpoints B)) (offCover : ∀ e ∈ B, e ∉ cs.flatMap circuit) : False := by
  obtain ⟨mr,matchSplit⟩ := remainder blueND blueSub
  have blueStrict (e : Edge) (he : e ∈ B) : e.1 < e.2 := by
    have nd := (List.nodup_flatMap.mp (perfect.nodup_iff.mpr (List.nodup_range n))).1 e (blueSub he)
    exact lt_of_le_of_ne (normM e (blueSub he)) (by simpa using nd)
  have strict := cover_exchange_lt w sym sep cs B R cover nonempty blueStrict blueND redSub redND balance offCover
  have cert : (endpoints (R++mr)).Perm (List.range n) := by
    apply List.Perm.trans _ perfect
    apply List.Perm.trans _ (matchSplit.symm.flatMap_right _)
    simpa [endpoints] using balance.append_right (endpoints mr)
  have cmp := maxM _ cert
  have eq : edgeWeight w m = edgeWeight w (B++mr) := total_perm _ matchSplit
  have add (x y : List Edge) : edgeWeight w (x++y) = edgeWeight w x + edgeWeight w y := total_append _ _ _
  rw [eq,add,add] at cmp
  omega

end OrdinaryEulerianSwap
#print axioms OrdinaryEulerianSwap.excludes
#print axioms OrdinaryEulerianSwap.cover_exchange_lt
