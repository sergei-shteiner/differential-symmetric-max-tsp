import OrdinaryGlobalForests
import OrdinarySquareRingRepairJoint

/-! A certificate for a ring with two fixed base forests. The returned
sides can cross the entire second graph. Each color supplies its links
in a leaf-removal order on contracted paths. -/
namespace OrdinaryRingExtension
open OrdinaryColors OrdinaryGlobalForests
open OrdinaryTriangleQuotient (Peel degree project liftForest lift_forest)
open OrdinaryExchangeRuns (canonical)
open OrdinaryPhysicalSquareAssembly OrdinaryPhysicalSquareRing OrdinarySquareRingRepairTiles
open OrdinarySquareRingTransitions (Color)
open OrdinaryTwoColors PathSplice TourAlgorithm
attribute [local instance 2000] instBEqOfDecidableEq

def peeled : List Edge → Bool
  | [] => true
  | e::es => decide (degree e.1 es=0 ∨ degree e.2 es=0) && peeled es

theorem peeled_iff (es : List Edge) : peeled es=true ↔ Peel es := by
  induction es with
  | nil => exact ⟨fun _ => .nil,fun _ => rfl⟩
  | cons e es ih =>
    simp only [peeled,Bool.and_eq_true_iff,decide_eq_true_eq,ih]
    exact ⟨fun ⟨l,r⟩ => .cons l r,fun h => by cases h with | cons a b => exact ⟨a,b⟩⟩

def accepts (f : Forest) (es : List Edge) :=
  decide (endpoints es).Nodup && es.all (allowed f) && peeled (es.map (project (pathId f)))

theorem lift_spec (f : Forest) (nd : (cities f).Nodup) (es : List Edge) (yes : accepts f es=true) :
    (cities (liftForest f es)).Perm (cities f) ∧
    (classEdges (liftForest f es)).Perm (es.map canonical ++ classEdges f) := by
  obtain ⟨⟨ports,localOK⟩,order⟩ := (show ((endpoints es).Nodup ∧ ∀ e∈es, allowed f e=true) ∧
    Peel (es.map (project (pathId f))) from by
      simpa only [accepts,Bool.and_eq_true_iff,decide_eq_true_eq,List.all_eq_true,peeled_iff] using yes)
  have h := absorbable_of_local nd ports (fun e he => (allowed_iff f e).mp (localOK e he))
  have lift := lift_forest (pathId f) f es h.internal h.crossing ports h.free order
  exact ⟨lift.1,lift.2.1⟩

def inventory (p : List (Tile × Bool)) (red blue : Forest) (o : Color → Forest) :=
  let tiles := p.map Prod.fst
  (tiles.flatMap internal ++ ringLinks tiles ++ tiles.map side01 ++ (classEdges red ++ classEdges blue)) ++
    OrdinarySquareRingRepairJoint.three o

/-- Verify a choice of side per tile and a leaf order per color. No local
isolation, restrictions on the union of the two forests, or matching
decomposition of the base graph are assumed. -/
theorem five (p : List (Tile × Bool)) (ok : ∀ i∈p,admissible i.1.row)
    (legal : ∀ i∈p,i.2=true → rigid i.1.row=true)
    (two : 2 ≤ switchCount ((p.map applied).map Tile.row))
    (o : Color → Forest) (os vs : List Nat) (out : ∀ c,(cities (o c)).Perm os)
    (span : ((p.map Prod.fst).flatMap nodes ++ os).Perm vs) (nd : vs.Nodup)
    (red blue : Forest) (rs : (cities red).Perm vs) (bs : (cities blue).Perm vs)
    (r b : List Edge) (rr : accepts red r=true) (bb : accepts blue b=true)
    (cover : (r.map canonical ++ b.map canonical).Perm (p.map selectedSide)) :
    ∃ cs : List Forest, cs.length=5 ∧ (∀ t∈cs,(cities t).Perm vs) ∧
      (cs.flatMap classEdges).Perm (inventory p red blue o) := by
  obtain ⟨f,acc⟩ := arbitrary p (List.nodup_append.mp (span.nodup_iff.mpr nd)).1 ok legal two
  obtain ⟨rv,re⟩ := lift_spec red (rs.nodup_iff.mpr nd) r rr
  obtain ⟨bv,be⟩ := lift_spec blue (bs.nodup_iff.mpr nd) b bb
  apply OrdinarySquareRingRepairJoint.combine f o (liftForest red r,liftForest blue b) _ os vs span
    (fun c => (acc.1 c).1) out ⟨rv.trans rs,bv.trans bs⟩
  apply Multiset.coe_eq_coe.mp
  have hr := Multiset.coe_eq_coe.mpr re
  have hb := Multiset.coe_eq_coe.mpr be
  have hc := Multiset.coe_eq_coe.mpr cover
  have hl := Multiset.coe_eq_coe.mpr acc.2.2
  simp only [←Multiset.coe_add] at hr hb hc hl ⊢

  rw [hr,hb,←hl,←hc]
  change ((↑(leftEdges f) : Multiset Edge) + _) = _
  ac_rfl

end OrdinaryRingExtension
#print axioms OrdinaryRingExtension.peeled_iff
#print axioms OrdinaryRingExtension.lift_spec
#print axioms OrdinaryRingExtension.five
