import OrdinaryChordMenus

/-! A complete polynomial trial on cycles with eligible one-chord
exchanges, mixed with tight blocks and budget-priced multi-chord blocks. -/
namespace OrdinaryChordMenuAlgorithm
open OrdinaryFactor OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryRelaxedCover
  OrdinarySourceTightQuotient OrdinarySourceForestDensity OrdinarySourceTightSets OrdinarySourceOrientation
  OrdinarySourceTightPacking OrdinaryTightRainbowRequests OrdinaryTightKitePhysical OrdinaryTightRainbowExternal
  OrdinaryTightKiteGuarantee OrdinaryFiveSimpleSource OrdinaryColors TourAlgorithm PathSplice Finset
open OrdinaryExteriorPalettePacking (Block Tags)
open OrdinaryUncoveredRimAlgorithm (family orderOf tightBlock)
open OrdinaryChordCreditChoice (Budget Row)
open OrdinaryChordMenus (Exchange row)
variable {n : Nat}
attribute [local instance 2000] instBEqOfDecidableEq
set_option maxHeartbeats 1500000

def trial (cs : List (List (Fin n))) (H : List Edge) (w : Weights) (ts : Tags) :=
  OrdinaryChordCreditAlgorithm.trialWith cs H w ts (OrdinaryChordMenus.row cs H w (links ts))

variable (h : 5≤n) (c : First n 2) (m : First n 1) (x : Third (relaxed h c m)) (w : Weights)

def run? : Option (Tour (List.range n)) := OrdinaryChordCreditAlgorithm.runWith h c m x w row

def Fits (ts : Tags) :=
  let cs := cyclesOf c; let B := family cs; let H := physicalBag h c m x w; let ext := links ts
  Separate B ∧ (∀v : Fin n,∃U∈B,v∈U) ∧ ts.map Prod.snd=connecting B H ∧
  (∀U∈B,∀i,degree U (ext i)≤1) ∧
  ∀U∈B,tightBlock H U ∨ Budget H U (orderOf cs U) w ∨ Exchange H U (orderOf cs U) ext

theorem sufficient (sym : ∀u v,w u v=w v u) (nn : ∀u v,0≤w u v)
    (ts : Tags) (fits : Fits h c m x w ts) : (trial (cyclesOf c) (physicalBag h c m x w) w ts).isSome=true := by
  let cs := cyclesOf c; let B := family cs; let H := physicalBag h c m x w
  let ext := links ts; let f := OrdinaryChordMenus.row cs H w ext
  obtain ⟨sep,cover,outside,one,rows⟩ := fits
  have bill : ((List.finRange 5).flatMap ext).Perm (connecting B H) := outside ▸ OrdinaryTightRainbowExternal.partition ts
  have good (U : Block n) (hu : U∈B) : Row H ext U w (f U) := by
    by_cases tight : tightBlock H U
    · apply OrdinaryChordMenus.dominates _ _ _ _ _ (OrdinaryChordCreditAlgorithm.row cs H w ext U)
      · rw [OrdinaryChordCreditAlgorithm.row,if_pos tight]
        obtain ⟨span,copies,ports⟩ := OrdinaryTightKiteSearch.physical h c m x w B U hu tight.2 tight.1 ext bill (one U hu)
        exact ⟨span,(total_perm (fun e : Edge => w e.1 e.2) copies).symm.le,ports⟩
      · intro i; exact .head _
    · rcases (rows U hu).resolve_left tight with budget|exchange
      · apply OrdinaryChordMenus.dominates _ _ _ _ _ (OrdinaryChordCreditAlgorithm.row cs H w ext U)
        · rw [OrdinaryChordCreditAlgorithm.row,if_neg tight]
          exact OrdinaryChordCreditChoice.physical h c m x w B U hu _ budget ext bill (one U hu)
        · intro i; exact .head _
      · exact OrdinaryChordMenus.exchange_row h c m x w nn B U hu ext bill (one U hu) exchange
  have occupied (U : Block n) (hu : U∈B) : U.Nonempty := by
    have sz := ((good U hu).1 0).length_eq
    rw [show (towns U).length=U.card by simp [towns]] at sz
    apply card_pos.mp
    rw [←sz]
    cases f U 0 <;> simp [Path.vertices]
  exact OrdinaryChordCreditAlgorithm.assemble h c m x w sym nn ts sep cover outside one occupied f good

theorem succeeds (sym : ∀u v,w u v=w v u) (nn : ∀u v,0≤w u v)
    (ok : let C := edgeList (chosen c); let M := edgeList (chosen m); let B := family (cyclesOf c)
      let R := heavyBag (relaxed h c m) (chosen x) C M w
      Fits h c m x w (paint B M R) ∨ Fits h c m x w (OrdinaryExteriorPaletteAlgorithm.palette B (physicalBag h c m x w))) :
    (run? h c m x w).isSome=true := by
  let cs := cyclesOf c; let B := family cs; let H := physicalBag h c m x w
  let C := edgeList (chosen c); let M := edgeList (chosen m); let R := heavyBag (relaxed h c m) (chosen x) C M w
  apply OrdinaryChordCreditAlgorithm.either_succeeds (trial cs H w (paint B M R))
    (fun _ => trial cs H w (OrdinaryExteriorPaletteAlgorithm.palette B H))
  rcases ok with first|second
  · exact .inl (sufficient h c m x w sym nn _ first)
  · exact .inr (sufficient h c m x w sym nn _ second)

theorem correct (even : n%2=0) (sym : ∀u v,w u v=w v u) (_nn : ∀u v,0≤w u v)
    (co : OptimalFirst w c) (mo : OptimalFirst w m) (xo : OptimalThird (relaxed h c m) w x)
    (t : Tour (List.range n)) (hit : run? h c m x w=some t) :
    4*cycleCost w (exact w (List.range n)).val ≤ 5*cycleCost w t.val :=
  OrdinaryChordCreditAlgorithm.correct_rule h c m x w row even sym co mo xo t hit

end OrdinaryChordMenuAlgorithm
#print axioms OrdinaryChordMenuAlgorithm.succeeds
#print axioms OrdinaryChordMenuAlgorithm.correct
