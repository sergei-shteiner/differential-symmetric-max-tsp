import OrdinaryChordMenuAlgorithm
import OrdinaryChordThreeCuts
import OrdinaryExteriorPortPaths
import OrdinaryChordCreditGuarantee

/-! A final local search tries paths obtained by reconnecting three arcs.
A local certificate may mix these paths, single-chord exchanges and ordinary
cuts. The algorithm optimizes over each color independently. -/
namespace OrdinaryChordThreeCutAlgorithm
open OrdinaryFactor OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryRelaxedCover
  OrdinarySourceTightQuotient OrdinarySourceForestDensity OrdinarySourceTightSets OrdinarySourceOrientation
  OrdinarySourceTightPacking OrdinaryTightRainbowRequests OrdinaryTightKitePhysical OrdinaryTightRainbowExternal
  OrdinaryTightKiteGuarantee OrdinaryFiveSimpleSource OrdinaryColors TourAlgorithm PathSplice Finset
open OrdinaryExteriorPalettePacking (Block Tags)
open OrdinaryUncoveredRimAlgorithm (family orderOf)
open OrdinaryChordCreditChoice (Row)
open OrdinaryTightKiteSearch (Table)
variable {n : Nat}
attribute [local instance 2000] instBEqOfDecidableEq
set_option maxHeartbeats 1500000

def pool (cs : List (List (Fin n))) (H : List Edge) (w : Weights) (ext : Palette) (U : Block n) :=
  let r := orderOf cs U
  let paths := OrdinaryChordMenus.menu r ++ OrdinaryChordThreeCuts.menu r ++ OrdinaryExteriorPortPaths.menu r
  let base := OrdinaryChordCreditAlgorithm.row cs H w ext U
  fun i => base i::paths

theorem port_path_mem (cs : List (List (Fin n))) (H : List Edge) (w : Weights) (ext : Palette)
    (U : Block n) (i : Fin 5) {p : Path Nat} (hp : p∈OrdinaryExteriorPortPaths.menu (orderOf cs U)) :
    p∈pool cs H w ext U i := .tail _ (List.mem_append_right _ hp)

def row (cs : List (List (Fin n))) (H : List Edge) (w : Weights) (ext : Palette) (U : Block n) : Table :=
  OrdinaryChordMenus.maximize w U ext (pool cs H w ext U)

def CanPay (cs : List (List (Fin n))) (H : List Edge) (w : Weights) (ext : Palette) (U : Block n) :=
  ∃f : Table,Row H ext U w f ∧ ∀i,f i∈pool cs H w ext U i

theorem choose_row (cs : List (List (Fin n))) (H : List Edge) (w : Weights) (ext : Palette) (U : Block n)
    (can : CanPay cs H w ext U) : Row H ext U w (row cs H w ext U) := by
  obtain ⟨f,good,present⟩ := can
  exact OrdinaryChordMenus.maximize_spec _ _ _ _ _ f good present

/-- On a genuine cycle the local feasibility hypothesis is exactly a
check on the five paths already computed by the algorithm. -/
theorem canPay_iff (cs : List (List (Fin n))) (H : List Edge) (w : Weights) (ext : Palette)
    (U : Block n) (size : 2≤U.card) : CanPay cs H w ext U ↔ Row H ext U w (row cs H w ext U) := by
  refine ⟨choose_row cs H w ext U,?_⟩
  intro good
  refine ⟨_,good,fun i => ?_⟩
  let xs := pool cs H w ext U i
  let eligible := xs.filter (fun p => decide (p.vertices.Perm (towns U) ∧ OrdinaryTightKiteSearch.ports U ext i p))
  change OrdinaryChordCreditChoice.pick w eligible ∈ xs
  have pm := (good.1 i).length_eq.trans (show (towns U).length=U.card by simp [towns])
  change (OrdinaryChordCreditChoice.pick w eligible).vertices.length=U.card at pm
  have member : OrdinaryChordCreditChoice.pick w eligible∈eligible := by
    cases eq : eligible with
    | nil =>
      rw [eq] at pm
      change 1=U.card at pm; omega
    | cons a rest => exact (best_spec (OrdinaryChordCreditChoice.score w) a rest).1
  exact (List.mem_filter.mp member).1

def trial (cs : List (List (Fin n))) (H : List Edge) (w : Weights) (ts : Tags) :=
  OrdinaryChordCreditAlgorithm.trialWith cs H w ts (row cs H w (links ts))

variable (h : 5≤n) (c : First n 2) (m : First n 1) (x : Third (relaxed h c m)) (w : Weights)

def run? : Option (Tour (List.range n)) := OrdinaryChordCreditAlgorithm.runWith h c m x w row

def Fits (ts : Tags) :=
  let cs := cyclesOf c; let B := family cs; let H := physicalBag h c m x w
  ts.map Prod.snd=connecting B H ∧ (∀U∈B,∀i,degree U (links ts i)≤1) ∧ ∀U∈B,CanPay cs H w (links ts) U

theorem sufficient (sym : ∀u v,w u v=w v u) (nn : ∀u v,0≤w u v)
    (ts : Tags) (fits : Fits h c m x w ts) : (trial (cyclesOf c) (physicalBag h c m x w) w ts).isSome=true := by
  let cs := cyclesOf c; let B := family cs; let H := physicalBag h c m x w; let ext := links ts
  obtain ⟨outside,one,rows⟩ := fits
  obtain ⟨sep,cover⟩ := OrdinaryChordCreditGuarantee.partition c
  have good (U : Block n) (hu : U∈B) := choose_row cs H w ext U (rows U hu)
  have occupied (U : Block n) (hu : U∈B) : U.Nonempty := by
    have sz := ((good U hu).1 0).length_eq
    rw [show (towns U).length=U.card by simp [towns]] at sz
    apply card_pos.mp
    rw [←sz]
    cases row cs H w ext U 0 <;> simp [Path.vertices]
  exact OrdinaryChordCreditAlgorithm.assemble h c m x w sym nn ts sep cover outside one occupied _ good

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

end OrdinaryChordThreeCutAlgorithm
#print axioms OrdinaryChordThreeCutAlgorithm.canPay_iff
#print axioms OrdinaryChordThreeCutAlgorithm.choose_row
#print axioms OrdinaryChordThreeCutAlgorithm.succeeds
#print axioms OrdinaryChordThreeCutAlgorithm.correct
