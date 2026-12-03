import OrdinaryChordCreditAlgorithm
import OrdinaryChordLocalExchange

/-! List the two internal arc reversals for every chord of the selected
cycle. Every cut and both exchange paths for any displayed split occur in
this list. No Cartesian product of the five colour menus is needed. -/
namespace OrdinaryChordMenus
open OrdinaryFactor OrdinaryGlobalForests OrdinaryColors TourAlgorithm PathSplice
  OrdinarySourceTightQuotient OrdinarySourceTightPacking OrdinaryTightRainbowRequests
  OrdinaryTightKiteGuarantee OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryRelaxedCover
  OrdinarySourceForestDensity OrdinarySourceTightSets OrdinarySourceOrientation
  OrdinaryTightRainbowExternal OrdinaryTightKitePhysical OrdinaryFiveSimpleSource Finset
open OrdinaryTightKiteSearch (Table ports fullBag)
open OrdinaryUncoveredRimSource (innerBag)
open OrdinaryChordCreditChoice (Budget Row pick score)
open OrdinaryUncoveredRimAlgorithm (family orderOf tightBlock)
open OrdinaryChordLocalExchange (Block)
open private decode roundtrip from OrdinaryTightKiteSearch
open private pick_spec from OrdinaryChordCreditChoice
variable {n : Nat}
attribute [local instance 2000] instBEqOfDecidableEq
set_option maxHeartbeats 1500000

def splits : List Nat → List (List Nat × Nat × List Nat)
  | [] => []
  | v::vs => ([],v,vs)::(splits vs).map (fun (l,b,r) => (v::l,b,r))

private theorem split_listed (p : List Nat) (b : Nat) (q : List Nat) : (p,b,q)∈splits (p++b::q) := by
  induction p with
  | nil => exact .head _
  | cons a p ih => exact .tail _ (List.mem_map.mpr ⟨_,ih,rfl⟩)

def shapes : List Nat → List Block
  | [] => []
  | a::xs => (splits xs).filterMap (fun (p,b,q) =>
    if p.isEmpty || q.isEmpty then none else some ⟨a,b,decode p,decode q⟩)

private theorem shows_up (B : Block) : B∈shapes B.ring.vertices := by
  have shape : B.ring.vertices=B.a::(B.p.vertices++B.b::B.q.vertices) := by
    simp only [Block.ring,CappedShortLayers.join_vertices,List.append_assoc]
    rfl
  rw [shape]; unfold shapes
  have nonempty (p : Path Nat) : p.vertices.isEmpty=false := by cases p <;> rfl
  exact List.mem_filterMap.mpr ⟨_,split_listed _ _ _,by simp [nonempty,roundtrip]⟩

def cyclicOrders (r : List Nat) := r::(cuts r).map (fun g => g.path.vertices)
def menu (r : List Nat) : List (Path Nat) :=
  (cyclicOrders r).flatMap (fun s => (cuts s).map Gap.path ++ (shapes s).flatMap (fun B => [B.plus,B.minus]))

theorem listed (B : Block) (r : List Nat) (seen : B.ring.vertices∈cyclicOrders r) :
    B.candidates⊆menu r := by
  intro p hp
  apply List.mem_flatMap.mpr; refine ⟨_,seen,?_⟩
  rcases List.mem_append.mp hp with x|x
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨B,shows_up B,x⟩)
  · exact List.mem_append_left _ x

/-- Select the heaviest permitted spanning path separately for each colour. -/
def maximize (w : Weights) (U : Finset (Fin n)) (ext : Palette) (pool : Fin 5 → List (Path Nat)) : Table :=
  fun i => pick w ((pool i).filter (fun p => decide (p.vertices.Perm (towns U) ∧ ports U ext i p)))

theorem maximize_spec (H : List Edge) (w : Weights) (ext : Palette) (U : Finset (Fin n))
    (pool : Fin 5 → List (Path Nat)) (f : Table) (good : Row H ext U w f)
    (present : ∀i,f i∈pool i) : Row H ext U w (maximize w U ext pool) := by
  let opts (i : Fin 5) := (pool i).filter (fun p => decide (p.vertices.Perm (towns U) ∧ ports U ext i p))
  have mem (i : Fin 5) : f i∈opts i :=
    List.mem_filter.mpr ⟨present i,decide_eq_true ⟨good.1 i,good.2.2 i⟩⟩
  have win (i : Fin 5) := pick_spec w _ _ (mem i)
  have read (i : Fin 5) : (pick w (opts i)).vertices.Perm (towns U) ∧ ports U ext i (pick w (opts i)) :=
    of_decide_eq_true (List.mem_filter.mp (win i).1).2
  exact ⟨fun i => (read i).1,good.2.1.trans (OrdinaryChordCreditChoice.weight_flat _ _ _ w (fun i _ => (win i).2)),
    fun i => (read i).2⟩

def row (cs : List (List (Fin n))) (H : List Edge) (w : Weights) (ext : Palette) (U : Finset (Fin n)) : Table :=
  let base := OrdinaryChordCreditAlgorithm.row cs H w ext U
  let paths := menu (orderOf cs U)
  maximize w U ext (fun i => base i::paths)

theorem dominates (cs : List (List (Fin n))) (H : List Edge) (w : Weights) (ext : Palette)
    (U : Finset (Fin n)) (f : Table) (good : Row H ext U w f)
    (present : ∀i,f i∈(OrdinaryChordCreditAlgorithm.row cs H w ext U i)::menu (orderOf cs U)) :
    Row H ext U w (row cs H w ext U) := maximize_spec _ _ _ _ _ f good present

/-- All tests are on the physical block before constructing its five rows.
The sum s+t counts appearances of the same chord. -/
def Exchange (H : List Edge) (U : Finset (Fin n)) (r : List Nat) (ext : Palette) :=
  ∃ (B : Block) (s t : Nat) (sides : List Edge),
    B.ring.vertices∈cyclicOrders r ∧ B.ring.vertices.Perm (towns U) ∧ 3≤B.ring.vertices.length ∧
    (innerBag H U).Perm (sides++List.replicate (s+t) B.chord) ∧ sides⊆B.rim ∧
    (∀e∈B.rim,sides.count e+s*B.leftCuts.count e+t*B.rightCuts.count e≤5) ∧
    (requests U ext).card+s+t≤5 ∧ ∀v∈B.ring.vertices,(endpoints H).count v≤8

variable (h : 5≤n) (c : First n 2) (m : First n 1) (x : Third (relaxed h c m)) (w : Weights)

theorem exchange_row (nn : ∀u v,0≤w u v) (F : Family n) (U : Finset (Fin n)) (hu : U∈F)
    (ext : Palette) (bill : ((List.finRange 5).flatMap ext).Perm (connecting F (physicalBag h c m x w)))
    (one : ∀i,(around U (ext i)).length≤1)
    (ok : Exchange (physicalBag h c m x w) U (orderOf (cyclesOf c) U) ext) :
    Row (physicalBag h c m x w) ext U w (row (cyclesOf c) (physicalBag h c m x w) w ext U) := by
  let H := physicalBag h c m x w
  obtain ⟨B,s,t,es,seen,span,len,pm,support,capacity,space,degree⟩ := ok
  let I := es++List.replicate (s+t) B.chord
  have size := span.length_eq.trans (show (towns U).length=U.card by simp [towns])
  have nd := span.nodup_iff.mpr ((U.sort_nodup (·≤·)).map Fin.val_injective)
  have dens := (OrdinarySourcePhysicalDensity.physical h c m x w U (by omega)).2
  change (innerBag H U).length≤5*(U.card-1) at dens
  have here (i : Fin 5) (ri : i∈requests U ext) : site U ext i∈B.ring.vertices := span.mem_iff.mpr (at_block ri)
  have ends (i : Fin 5) (ri : i∈requests U ext) :
      OrdinaryUncoveredRimHall.load (requests U ext) (site U ext) (site U ext i)+(endpoints I).count (site U ext i)≤8 := by
    have same := (pm.flatMap_right (fun e => [e.1,e.2])).count_eq (site U ext i)
    change (endpoints (innerBag H U)).count _=(endpoints I).count _ at same
    rw [←same]
    exact (charge U F hu (site U ext i) H ext bill).trans (degree _ (here i ri))
  obtain ⟨f,vs,cover,ports,source⟩ := OrdinaryChordLocalExchange.paths B nd len s t es support capacity
    I rfl (by rw [size,←pm.length_eq]; exact dens) (requests U ext) (site U ext) space here ends
  apply dominates _ _ _ _ _ f
  · refine ⟨fun i => (vs i).trans span,OrdinaryUncoveredRimSource.weight_mono w nn (pm.subperm.trans cover),?_⟩
    intro i e he v hv endp
    have mem : e∈(List.finRange 5).flatMap ext := List.mem_flatMap.mpr ⟨i,List.mem_finRange _,he⟩
    have cross := of_decide_eq_true (List.mem_filter.mp (bill.mem_iff.mp mem)).2
    obtain ⟨req,eq⟩ := read_port (one i) he hv endp (fun both => cross.2 ⟨U,hu,both⟩)
    exact eq ▸ ports i req
  · intro i; exact .tail _ (listed B _ seen (source i))

end OrdinaryChordMenus
#print axioms OrdinaryChordMenus.listed
#print axioms OrdinaryChordMenus.exchange_row
