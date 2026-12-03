import OrdinaryUncoveredRimSource

/-! Executable branch on the cycles of the *selected* initial two-factor.
Its interface takes just the three matchings and the original prices. -/
namespace OrdinaryUncoveredRimAlgorithm
open OrdinaryFactor OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryRelaxedCover
  OrdinarySourceTightQuotient OrdinarySourceForestDensity OrdinarySourceTightSets OrdinarySourceOrientation
  OrdinaryTightRainbowRequests OrdinaryTightKitePhysical OrdinaryTightRainbowExternal
  OrdinaryTightKiteGuarantee OrdinaryFiveSimpleSource OrdinaryColors TourAlgorithm PathSplice Finset
open OrdinaryUncoveredRimSource (Compatible Rim Row innerBag)
open private color from OrdinaryUncoveredRimSource
variable {n : Nat}
set_option maxHeartbeats 650000
-- Iterate over members of each computed family when checking its rows.
attribute [local instance 2100] Finset.decidableDforallFinset Finset.decidableExistsAndFinset

def family (cs : List (List (Fin n))) : Family n := (cs.map List.toFinset).toFinset

def orderOf (cs : List (List (Fin n))) (U : Finset (Fin n)) : List Nat :=
  ((cs.find? (fun r => decide (r.toFinset=U))).getD []).map Fin.val

def tightBlock (H : List Edge) (U : Finset (Fin n)) := 3≤U.card ∧ Tight H U

instance (H : List Edge) (U : Finset (Fin n)) : Decidable (tightBlock H U) := by
  unfold tightBlock Tight; infer_instance

/-- All tests refer to the displayed cycles and physical edge lists. -/
def Accepts (cs : List (List (Fin n))) (C M R : List Edge) : Prop :=
  let B := family cs; let H := C++C++M++M++R
  Separate B ∧ (∀v : Fin n,∃U∈B,v∈U) ∧ Compatible B C M R ∧
  ∀U∈B,tightBlock H U ∨ Rim H U (orderOf cs U)

instance (U : Finset (Fin n)) (H : List Edge) (r : List Nat) : Decidable (Rim H U r) := by
  unfold Rim
  infer_instance

instance (B : Family n) (C M R : List Edge) : Decidable (Compatible B C M R) := by
  unfold Compatible
  infer_instance

instance (B : Family n) : Decidable (Separate B) := by
  unfold Separate
  infer_instance

instance (cs : List (List (Fin n))) (C M R : List Edge) : Decidable (Accepts cs C M R) := by
  unfold Accepts
  dsimp only
  infer_instance

def row (cs : List (List (Fin n))) (H : List Edge) (ext : Palette) (U : Finset (Fin n)) :
    Fin 5 → Path Nat :=
  if tightBlock H U then OrdinaryTightKiteSearch.row U H ext
  else OrdinaryUncoveredRimSearch.result (orderOf cs U) (innerBag H U) (requests U ext) (site U ext)

def forests (cs : List (List (Fin n))) (C M R : List Edge) : List Forest :=
  let B := family cs; let H := C++C++M++M++R
  packed n B M R (row cs H (links (paint B M R)))

def raw? (cs : List (List (Fin n))) (C M R : List Edge) (w : Weights) : Option (List Nat) :=
  if Accepts cs C M R then some (finish w (List.range n) (forests cs C M R)) else none

variable (h : 5≤n) (c : First n 2) (m : First n 1) (x : Third (relaxed h c m)) (w : Weights)

def run? : Option (List Nat) :=
  let C := edgeList (chosen c); let M := edgeList (chosen m)
  raw? (cyclesOf c) C M (heavyBag (relaxed h c m) (chosen x) C M w) w

theorem selected (yes :
    let C := edgeList (chosen c); let M := edgeList (chosen m)
    Accepts (cyclesOf c) C M (heavyBag (relaxed h c m) (chosen x) C M w)) :
    let C := edgeList (chosen c); let M := edgeList (chosen m); let R := heavyBag (relaxed h c m) (chosen x) C M w
    let out := forests (cyclesOf c) C M R
    out.length=5 ∧ (∀f∈out,(cities f).Perm (List.range n)) ∧ (physicalBag h c m x w).Subperm (out.flatMap classEdges) := by
  let cs := cyclesOf c; let B := family cs
  let C := edgeList (chosen c); let M := edgeList (chosen m); let R := heavyBag (relaxed h c m) (chosen x) C M w
  let H := physicalBag h c m x w; let ts := paint B M R; let ext := links ts
  obtain ⟨sep,cover,caps,rows⟩ := yes
  change Separate B at sep
  change ∀U∈B,tightBlock H U ∨ Rim H U (orderOf cs U) at rows
  obtain ⟨outside,one⟩ := color B sep C M R caps
  have eq : H=C++C++M++M++R := rfl
  change ts.map Prod.snd=connecting B (C++C++M++M++R) at outside
  rw [←eq] at outside
  have bill : ((List.finRange 5).flatMap ext).Perm (connecting B H) := outside ▸ OrdinaryTightRainbowExternal.partition ts
  have member (U : Finset (Fin n)) (hu : U∈B) : U.Nonempty := by
    apply card_pos.mp
    rcases rows U hu with t|⟨len,pm,_⟩
    · exact lt_of_lt_of_le (by decide : 0<3) t.1
    · have sz : (orderOf cs U).length=U.card := pm.length_eq.trans (by simp [OrdinarySourceTightPacking.towns]); omega
  apply OrdinaryUncoveredRimSource.packed_spec h c m x w B sep cover caps member
  change ∀U∈B,Row H ext U (row cs H ext U)
  intro U hu
  by_cases tight : tightBlock H U
  · rw [row,if_pos tight]
    obtain ⟨span,copies,ports⟩ := OrdinaryTightKiteSearch.physical h c m x w B U hu tight.2 tight.1 ext bill (one U hu)
    exact ⟨span,copies.symm.subperm,ports⟩
  · rw [row,if_neg tight]
    exact OrdinaryUncoveredRimSource.rim_spec h c m x w B U hu (orderOf cs U) ((rows U hu).resolve_left tight)
      ext bill (one U hu)

theorem succeeds_iff :
    let C := edgeList (chosen c); let M := edgeList (chosen m)
    (run? h c m x w).isSome=true ↔ Accepts (cyclesOf c) C M (heavyBag (relaxed h c m) (chosen x) C M w) := by
  unfold run? raw?; dsimp only; split <;> simp_all

theorem correct (even : n%2=0) (sym : ∀u v,w u v=w v u) (nn : ∀u v,0≤w u v)
    (co : OptimalFirst w c) (mo : OptimalFirst w m) (xo : OptimalThird (relaxed h c m) w x)
    (t : List Nat) (found : run? h c m x w=some t) :
    t.Perm (List.range n) ∧ 4*cycleCost w (exact w (List.range n)).val ≤ 5*cycleCost w t := by
  unfold run? raw? at found
  dsimp only at found
  split at found
  · rename_i yes
    obtain rfl := Option.some.inj found
    obtain ⟨len,span,copies⟩ := selected h c m x w yes
    have bill := all_charge w sym nn (List.range n) (forests (cyclesOf c) (edgeList (chosen c)) (edgeList (chosen m))
      (heavyBag (relaxed h c m) (chosen x) (edgeList (chosen c)) (edgeList (chosen m)) w))
    rw [len] at bill
    exact ⟨finish_tour w _ _ span,(source_weight h c m x w even sym co mo xo).trans
      ((OrdinaryUncoveredRimSource.weight_mono w nn copies).trans bill)⟩
  · cases found

end OrdinaryUncoveredRimAlgorithm
#print axioms OrdinaryUncoveredRimAlgorithm.selected
#print axioms OrdinaryUncoveredRimAlgorithm.succeeds_iff
#print axioms OrdinaryUncoveredRimAlgorithm.correct
