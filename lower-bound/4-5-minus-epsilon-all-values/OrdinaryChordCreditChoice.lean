import OrdinaryChordCredit

/-! Best admissible cut for each of five colours. Once the exterior
palette is fixed, the five local scores can be optimised independently. -/
namespace OrdinaryChordCreditChoice
open OrdinaryFactor OrdinaryGlobalForests OrdinaryColors TourAlgorithm PathSplice
  OrdinarySourceTightQuotient OrdinarySourceTightPacking OrdinaryTightRainbowRequests
  OrdinaryTightKiteGuarantee OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryRelaxedCover
  OrdinarySourceForestDensity OrdinarySourceTightSets OrdinarySourceOrientation
  OrdinaryTightRainbowExternal OrdinaryTightKitePhysical OrdinaryFiveSimpleSource Finset
open OrdinaryTightKiteSearch (Table ports fullBag)
open OrdinaryUncoveredRimSource (innerBag)
open private pair_capacity from OrdinaryUncoveredRimSource
variable {n : Nat}
attribute [local instance 2000] instBEqOfDecidableEq

def score (w : Weights) (p : Path Nat) := edgeWeight w (pathEdges p)

def options (r : List Nat) (U : Finset (Fin n)) (ext : Palette) (i : Fin 5) :=
  ((cuts r).map Gap.path).filter (fun p => decide (ports U ext i p))

def pick (w : Weights) : List (Path Nat) → Path Nat
  | [] => .single 0
  | p::ps => best (score w) p ps

private theorem pick_spec (w : Weights) (xs : List (Path Nat)) (p : Path Nat) (hp : p∈xs) :
    pick w xs∈xs ∧ score w p≤score w (pick w xs) := by
  cases xs with
  | nil => simp at hp
  | cons a xs => exact ⟨(best_spec ..).1,(best_spec ..).2 _ hp⟩

def row (r : List Nat) (w : Weights) (U : Finset (Fin n)) (ext : Palette) : Table :=
  fun i => pick w (options r U ext i)

theorem weight_flat {A : Type} (ls : List A) (f g : A→List Edge) (w : Weights)
    (le : ∀a∈ls,edgeWeight w (f a)≤edgeWeight w (g a)) :
    edgeWeight w (ls.flatMap f)≤edgeWeight w (ls.flatMap g) := by
  induction ls with
  | nil => exact le_refl _
  | cons a ls ih =>
    have head := le a (.head _)
    have tail := ih (fun i hi => le i (.tail _ hi))
    simpa only [edgeWeight,List.flatMap_cons,total_append] using (add_le_add head tail :
      edgeWeight w (f a)+edgeWeight w (ls.flatMap f)≤edgeWeight w (g a)+edgeWeight w (ls.flatMap g))

def Row (H : List Edge) (ext : Palette) (U : Finset (Fin n)) (w : Weights) (f : Table) :=
  (∀i,(f i).vertices.Perm (towns U)) ∧ edgeWeight w (innerBag H U)≤edgeWeight w (fullBag f) ∧
  ∀i,ports U ext i (f i)

def Budget (H : List Edge) (U : Finset (Fin n)) (r : List Nat) (w : Weights) :=
  3≤r.length ∧ r.Perm (towns U) ∧ (∀v∈r,(endpoints H).count v≤8) ∧
  ∃b : Int,(∀e∈circuit r,b≤w e.1 e.2) ∧ OrdinaryChordCredit.Room r (innerBag H U) w b

theorem physical (h : 5≤n) (c : First n 2) (m : First n 1) (x : Third (relaxed h c m)) (w : Weights)
    (B : Family n) (U : Finset (Fin n)) (hu : U∈B) (r : List Nat)
    (ok : Budget (physicalBag h c m x w) U r w) (ext : Palette)
    (bill : ((List.finRange 5).flatMap ext).Perm (connecting B (physicalBag h c m x w)))
    (one : ∀i,(around U (ext i)).length≤1) :
    Row (physicalBag h c m x w) ext U w (row r w U ext) := by
  let H := physicalBag h c m x w
  obtain ⟨len,perm,cap,b,floor,room⟩ := ok
  have nd := perm.nodup_iff.mpr ((U.sort_nodup (·≤·)).map Fin.val_injective)
  have size : r.length=U.card := perm.length_eq.trans (by simp [towns])
  have dense := (OrdinarySourcePhysicalDensity.physical h c m x w U (by omega)).2
  change (innerBag H U).length≤5*(U.card-1) at dense
  have localCap (e : Edge) (_ : e∈innerBag H U) : (innerBag H U).count e≤5 :=
    ((List.filter_sublist ..).subperm.count_le e).trans (pair_capacity h c m x w e)
  have here (i : Fin 5) (ri : i∈requests U ext) : site U ext i∈r := perm.mem_iff.mpr (at_block ri)
  obtain ⟨f,live,_,pay,ends⟩ := OrdinaryChordCredit.witnesses r nd len _ localCap
    (by simpa only [size] using dense) (requests U ext) (site U ext) here
    (fun i ri => (charge U B hu (site U ext i) H ext bill).trans (cap _ (here i ri))) w b floor room
  have listed (i : Fin 5) : f i∈options r U ext i := by
    refine List.mem_filter.mpr ⟨live i,decide_eq_true ?_⟩
    intro e he v hv endp
    have mem : e∈(List.finRange 5).flatMap ext := List.mem_flatMap.mpr ⟨i,List.mem_finRange _,he⟩
    have cross := of_decide_eq_true (List.mem_filter.mp (bill.mem_iff.mp mem)).2
    obtain ⟨req,eq⟩ := read_port (one i) he hv endp (fun both => cross.2 ⟨U,hu,both⟩)
    exact eq ▸ ends i req
  have chosen (i : Fin 5) := pick_spec w _ _ (listed i)
  refine ⟨?_,pay.trans (weight_flat _ _ _ w (fun i _ => (chosen i).2)),?_⟩
  · intro i
    obtain ⟨gap,hg,eq⟩ := List.mem_map.mp (List.mem_filter.mp (chosen i).1).1
    change (pick w (options r U ext i)).vertices.Perm (towns U)
    rw [←eq]; exact (cuts_spec hg).1.trans perm
  · intro i; exact of_decide_eq_true (List.mem_filter.mp (chosen i).1).2

end OrdinaryChordCreditChoice
#print axioms OrdinaryChordCreditChoice.physical
