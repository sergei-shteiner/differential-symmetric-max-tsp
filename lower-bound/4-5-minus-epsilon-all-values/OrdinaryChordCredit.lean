import OrdinaryUncoveredRimAlgorithm

/-! A price comparison can pay for an arbitrary number of internal chords.
A cut of an s-city rim uses s-1 rim edges. The five cuts can first cover
the requested rim multiplicities, and their remaining edges earn at least
the least rim price apiece. -/
namespace OrdinaryChordCredit
open OrdinaryFactor OrdinaryGlobalForests OrdinaryColors OrdinaryUncoveredRimHall PathSplice TourAlgorithm
open OrdinaryTightKiteSearch (Table fullBag)

def kept (r : List Nat) (H : List Edge) := H.filter (fun e => decide (e∈circuit r))
def chords (r : List Nat) (H : List Edge) := H.filter (fun e => decide (e∉circuit r))

def Room (r : List Nat) (H : List Edge) (w : Weights) (b : Int) :=
  edgeWeight w (chords r H) ≤ b * ((5*(r.length-1) : Nat) - ((kept r H).length : Int))

private theorem split_bag (r : List Nat) (H : List Edge) : ((kept r H)++(chords r H)).Perm H := by
  induction H with
  | nil => exact List.Perm.refl _
  | cons e H ih =>
    by_cases h : e∈circuit r
    · simpa [kept,chords,h] using ih.cons e
    · simpa [kept,chords,h] using (List.perm_middle (a:=e) (l₁:=kept r H) (l₂:=chords r H)).trans (ih.cons e)

theorem cheap (r : List Nat) (H : List Edge) (w : Weights) (b : Int) (pos : 0≤b)
    (density : H.length≤5*(r.length-1)) (below : ∀e∈chords r H,w e.1 e.2≤b) :
    Room r H w b := by
  have cap := total_bound (f:=fun e : Edge => w e.1 e.2) (xs:=chords r H) b below
  have size := (split_bag r H).length_eq
  rw [List.length_append] at size
  have n : ((chords r H).length : Int) ≤ ((5*(r.length-1) : Nat) : Int)-((kept r H).length : Int) := by omega
  unfold Room
  exact cap.trans (by simpa only [mul_comm b] using mul_le_mul_of_nonneg_right n pos)

private theorem spare_weight (H P : List Edge) (w : Weights) (b : Int) (sub : H.Subperm P)
    (floor : ∀e∈P,b≤w e.1 e.2) :
    edgeWeight w H + b*((P.length:Int)-(H.length:Int)) ≤ edgeWeight w P := by
  obtain ⟨mid,order,sl⟩ := sub
  obtain ⟨extra,full⟩ := sl.exists_perm_append
  have eq := full.trans (order.append_right _)
  have pay : b*(extra.length:Int) ≤ edgeWeight w extra := by
    have low (es : List Edge) (good : ∀e∈es,b≤w e.1 e.2) : b*(es.length:Int)≤edgeWeight w es := by
      induction es with
      | nil => simp [edgeWeight,total]
      | cons e es ih =>
        have a := good e (.head _)
        have tail := ih (fun z hz => good z (.tail _ hz))
        change b*((e::es).length:Int)≤w e.1 e.2+edgeWeight w es
        simp only [List.length_cons,Nat.cast_succ,mul_add,mul_one]; omega
    exact low _ (fun e he => floor e (eq.mem_iff.mpr (List.mem_append_right _ he)))
  have count := eq.length_eq
  rw [List.length_append] at count
  have gap : (P.length:Int)-(H.length:Int)=(extra.length:Int) := by omega
  rw [gap]
  have value := total_perm (fun e : Edge => w e.1 e.2) eq
  change edgeWeight w P=edgeWeight w (H++extra) at value
  rw [value,show edgeWeight w (H++extra)=edgeWeight w H+edgeWeight w extra from total_append ..]
  omega

private theorem kept_on (r : List Nat) (H : List Edge) : kept r H⊆circuit r :=
  fun _ h => of_decide_eq_true (List.mem_filter.mp h).2

attribute [local instance 2000] instBEqOfDecidableEq

/-- A witness using only rim cuts pays for the *entire* internal bag.
There is no bound on the number, position or multiplicity of its chords
beyond the three physical capacity inequalities written here. -/
theorem witnesses (r : List Nat) (nd : r.Nodup) (len : 3≤r.length)
    (H : List Edge) (cap : ∀e∈H,H.count e≤5) (density : H.length≤5*(r.length-1))
    (requested : Finset (Fin 5)) (site : Fin 5 → Nat) (location : ∀i∈requested,site i∈r)
    (degree : ∀i∈requested,load requested site (site i)+(endpoints H).count (site i)≤8)
    (w : Weights) (b : Int) (floor : ∀e∈circuit r,b≤w e.1 e.2) (room : Room r H w b) :
    ∃ row : Table, (∀i,row i∈(cuts r).map Gap.path) ∧ (∀i,(row i).vertices.Perm r) ∧
      edgeWeight w H≤edgeWeight w (fullBag row) ∧ ∀i∈requested,OrdinaryTwoColors.endpoint (site i) (row i) := by
  let K := kept r H
  have sk : K.Sublist H := List.filter_sublist ..
  have support := kept_on r H
  have ends (v : Nat) : (endpoints K).count v ≤ (endpoints H).count v := by
    have eq := ((split_bag r H).flatMap_right (fun e => [e.1,e.2])).count_eq v
    rw [List.flatMap_append,List.count_append] at eq
    exact (Nat.le_add_right _ _).trans eq.le
  obtain ⟨row,live,span,sub,ports⟩ := OrdinaryUncoveredRimPaths.cut_paths r nd len K support
    (fun e he => (sk.subperm.count_le e).trans (cap e (sk.subset he))) (sk.length_le.trans density) requested site location
    (fun i hi => (Nat.add_le_add_left (ends _) _).trans (degree i hi))
  refine ⟨row,live,span,?_,ports⟩
  have path (i : Fin 5) : (pathEdges (row i)).length=r.length-1 ∧ pathEdges (row i)⊆circuit r := by
    obtain ⟨g,hg,eq⟩ := List.mem_map.mp (live i)
    rw [←eq]; have sides := (cuts_spec hg).2
    have size := sides.length_eq; have ringLen : (circuit r).length=r.length := by simpa using cover_length [r]
    simp only [List.length_cons,ringLen] at size
    exact ⟨by omega,fun _ he => sides.mem_iff.mp (.tail _ he)⟩
  have full : (fullBag row).length=5*(r.length-1) := by
    change ((List.finRange 5).flatMap (fun i => pathEdges (row i))).length=_
    simp only [List.length_flatMap,List.map_map,Function.comp_def,fun i => (path i).1]
    simp; omega
  have val := spare_weight K (fullBag row) w b sub (fun e he => by
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp he
    exact floor e ((path i).2 hi))
  rw [full] at val
  have eq := total_perm (fun e : Edge => w e.1 e.2) (split_bag r H)
  change edgeWeight w (K++chords r H)=edgeWeight w H at eq
  rw [show edgeWeight w (K++chords r H)=edgeWeight w K+edgeWeight w (chords r H) from total_append ..] at eq
  change edgeWeight w (chords r H)≤_ at room
  change edgeWeight w K+b*(((5*(r.length-1):Nat):Int)-(K.length:Int))≤_ at val
  rw [←eq]; exact (Int.add_le_add_left room _).trans val

end OrdinaryChordCredit
#print axioms OrdinaryChordCredit.cheap
#print axioms OrdinaryChordCredit.witnesses
