import OrdinaryFactorCompletionWork
import OrdinaryCycleCutBitWork
import OrdinaryRepairBitWork

/-! Signed binary evaluation of the weight-dependent stage of degree-two
completion, including the global choice of a rim to open. -/
namespace OrdinaryFactorCompletionBits
open TourAlgorithm PathSplice OrdinaryColors OrdinaryKiteFree TransferCycleClasses
open OrdinaryFactorCompletion OrdinaryTourBitWork
open CenterBitDistances (Number val width)
open OrdinaryCycleCutBitWork (route route_spec cutBound)
open private allCuts cuts_work chooseBits chosen cutPrice priced from OrdinaryCycleCutBitWork
open private cuts_spec from OrdinaryKiteFree
open private best_spec_bits cityEq cityEq_spec from OrdinaryTourBitWork
open private eq_cost appendCount appended from OrdinaryParityBitWork
open private visit visit_spec from OrdinaryForestFinishWork
open private lengthBits length_spec from OrdinaryRepairBitWork
open private cutCost least least_spec join from OrdinaryFactorCompletion
set_option maxHeartbeats 800000

private def rim (m : Matrix) (r : List Nat) : Number × Nat :=
  let cs := allCuts r
  let chosen := chooseBits m cs.1
  let v := cutPrice m chosen.1
  (v.1,cs.2+chosen.2+v.2+3)

def rimBudget (n B : Nat) := cutBound n B+4*n+10

private theorem rim_spec (m : Matrix) {n B : Nat} (fits : Fits m n B) (r : List Nat) (size : r.length≤n) :
    val (rim m r).1 = -cutCost (weights m) r ∧ width (rim m r).1≤B ∧ (rim m r).2≤rimBudget n B := by
  obtain ⟨eq,a⟩ := cuts_work r
  obtain ⟨er,b⟩ := chosen m fits (cuts r)
  change (chooseBits m (cuts r)).1=chooseCut (weights m) r at er
  obtain ⟨ev,wt,c⟩ := priced m fits (chooseCut (weights m) r)
  rw [(cuts_spec (weights m) r).1] at b
  have aa : r.length*(2*r.length+8)≤n*(2*n+8) := by gcongr
  have bb := Nat.mul_le_mul_right (4*n+9+40*(B+1)+2) size
  simp only [rim,eq,er,ev,cutCost,true_and]
  refine ⟨wt,?_⟩
  unfold rimBudget cutBound
  omega

private def cheapest (m : Matrix) : List (List Nat) → List Nat × Nat
  | [] => ([],1)
  | x::xs => let t := bestBits (rim m) x xs; (t.item,t.work+2)

def choiceBudget (n B : Nat) := 2+n*(rimBudget n B+40*(B+1)+2)

private theorem cheapest_spec (m : Matrix) {n B : Nat} (fits : Fits m n B) (rs : List (List Nat))
    (cnt : rs.length≤n) (sz : ∀r∈rs,r.length≤n) :
    (cheapest m rs).1=least (weights m) rs ∧ (cheapest m rs).2≤choiceBudget n B := by
  cases rs with
  | nil => simp [cheapest,least,selectBest,choiceBudget]; omega
  | cons r rs =>
    have h := best_spec_bits (rim m) (fun u => -cutCost (weights m) u) r rs B (rimBudget n B)
      (fun z hz => rim_spec m fits z (sz z hz))
    exact ⟨h.1,by
      have b := h.2.2.trans (Nat.mul_le_mul_right _ cnt)
      change (bestBits (rim m) r rs).work+2 ≤ 2+n*(rimBudget n B+40*(B+1)+2)
      omega⟩

private def rowEq : List Nat → List Nat → Bool × Nat
  | [],[] => (true,2)
  | [],_::_ | _::_,[] => (false,2)
  | x::xs,y::ys =>
    let c := cityEq x y
    if c.1 then let t := rowEq xs ys; (t.1,t.2+c.2+4)
    else (false,c.2+3)

private theorem row_eq (xs ys : List Nat) (H : Nat) (room : ∀v∈xs,v≤H) :
    (rowEq xs ys).1=decide (xs=ys) ∧ (rowEq xs ys).2≤2+xs.length*(2*H+6) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [rowEq]
  | cons x xs ih =>
    cases ys with
    | nil => simp [rowEq]
    | cons y ys =>
      have h := eq_cost x y
      have xv := room x (.head _)
      have t := ih ys (fun z hz => room z (.tail _ hz))
      by_cases same : x=y
      · subst y
        have good : (cityEq x x).1 = true := (cityEq_spec ..).trans (decide_eq_true rfl)
        simp only [rowEq,good,if_true,t.1,List.cons.injEq,true_and,List.length_cons,
          Nat.succ_mul xs.length (2*H+6)]
        omega
      · have bad : (cityEq x y).1=false := (cityEq_spec ..).trans (decide_eq_false same)
        have nope : x::xs≠y::ys := fun eq => same (List.cons.inj eq).1
        simp only [rowEq,bad,Bool.false_eq_true,if_false,decide_eq_false nope,
          List.length_cons,Nat.succ_mul xs.length (2*H+6)]
        exact ⟨True.intro,by omega⟩

private def remove (r : List Nat) : List (List Nat) → List (List Nat) × Nat
  | [] => ([],1)
  | x::xs =>
    let c := rowEq r x
    if c.1 then (xs,c.2+3)
    else let t := remove r xs; (x::t.1,c.2+t.2+4)

private theorem removed (r : List Nat) (rs : List (List Nat)) (H : Nat) (room : ∀v∈r,v≤H) :
    (remove r rs).1 = @List.erase (List Nat) instBEqOfDecidableEq rs r ∧
    (remove r rs).2 ≤ 1+rs.length*(6+r.length*(2*H+6)) := by
  induction rs with
  | nil => simp [remove]
  | cons x xs ih =>
    have h := row_eq r x H room
    by_cases same : r=x
    · subst x
      have good : (rowEq r r).1=true := h.1.trans (decide_eq_true rfl)
      simp only [remove,good,if_true,List.erase_cons_head,List.length_cons,
        Nat.succ_mul xs.length (6+r.length*(2*H+6))]
      exact ⟨True.intro,by omega⟩
    · have be : @BEq.beq (List Nat) instBEqOfDecidableEq x r = false := decide_eq_false (Ne.symm same)
      have bad : (rowEq r x).1=false := h.1.trans (decide_eq_false same)
      simp only [remove,bad,Bool.false_eq_true,if_false,List.erase_cons,be,
        ih.1,List.length_cons,Nat.succ_mul xs.length (6+r.length*(2*H+6))]
      exact ⟨True.intro,by omega⟩

/-- Convert paths to a city list once. With one or two such cities, find
the least expensive cycle edge in binary, open it and insert the cities. -/
def rows (m : Matrix) (c : Class) : List (List Nat) × Nat :=
  let p := visit c.paths
  let l := lengthBits p.1
  if p.1.isEmpty then (c.cycles,p.2+l.2+3)
  else if 3≤l.1 then (p.1::c.cycles,p.2+l.2+5)
  else
    let winner := cheapest m c.cycles
    let path := route m winner.1
    let head := appendCount p.1 path.1
    let tail := remove winner.1 c.cycles
    (head.1::tail.1,p.2+l.2+winner.2+path.2+head.2+tail.2+9)

def rowsBudget (n B H : Nat) := 20+15*n+choiceBudget n B+cutBound n B+n*(6+n*(2*H+6))

theorem rows_spec (m : Matrix) {n B H : Nat} (fit : Fits m n B) (c : Class)
    (paths : (cities c.paths).length≤n) (cnt : c.cycles.length≤n)
    (size : ∀ r∈c.cycles,r.length≤n) (ids : ∀ r∈c.cycles,∀ v∈r,v≤H) :
    (rows m c).1=completeRows (weights m) c ∧ (rows m c).2≤rowsBudget n B H := by
  obtain ⟨ep,bp⟩ := visit_spec c.paths
  obtain ⟨ew,bw⟩ := cheapest_spec m fit c.cycles cnt size
  let w := weights m
  let r := least w c.cycles
  have mem : r=[] ∨ r∈c.cycles := by
    by_cases e : c.cycles=[]
    · left; simp [r,least,e,selectBest]
    · exact Or.inr (least_spec w c.cycles e).1
  have len : r.length≤n := mem.elim (fun h => by simp [h]) (size r)
  have room : ∀ v∈r,v≤H := mem.elim (fun h => by simp [h]) (ids r)
  obtain ⟨er,br⟩ := route_spec m n B fit r len
  obtain ⟨ed,bd⟩ := removed r c.cycles H room
  have bdel : c.cycles.length*(6+r.length*(2*H+6))≤n*(6+n*(2*H+6)) := by gcongr
  by_cases empty : (cities c.paths).isEmpty
  · simp only [rows,completeRows,ep,length_spec,empty,if_true]
    exact ⟨True.intro,by unfold rowsBudget; omega⟩
  · by_cases enough : 3≤(cities c.paths).length
    · simp only [rows,completeRows,ep,length_spec,if_neg empty,if_pos enough]
      exact ⟨True.intro,by unfold rowsBudget; omega⟩
    · simp only [rows,completeRows,ep,length_spec,if_neg empty,if_neg enough,ew]
      change ((appendCount (cities c.paths) (route m r).1).1 :: (remove r c.cycles).1) = join w c r ∧ _
      rw [er,ed,appended]
      constructor
      · simp [join,cities]
      · change (visit c.paths).2+(4*(cities c.paths).length+1)+(cheapest m c.cycles).2+
            (route m r).2+(1+2*(cities c.paths).length)+(remove r c.cycles).2+9 ≤ _
        unfold rowsBudget
        omega

open OrdinaryInitialOptimization OrdinaryDegreeTwoDecode
open private decoded_cap decoded_valid from OrdinaryFactorCompletion
open private rows_fit from OrdinaryFactorCompletionWork

/-- In the actual streamed search, degree feasibility gives every size
and label bound required by the metered row routine. The charge here
starts after the edge representation has been decoded. -/
theorem partial_two (m : Matrix) {n B : Nat} (fit : Fits m n B) (x : Finset (EdgeId n))
    (cap : OrdinaryFactorLocalSearch.Partial 2 x) :
    let c := decode n (edgeList x)
    (rows m c).1=completeRows (weights m) c ∧ (rows m c).2≤rowsBudget n B n := by
  let c := decode n (edgeList x)
  have valid (e) (he : e ∈ edgeList x) := decoded_valid x he
  obtain ⟨span,_,long⟩ := decode_spec n (edgeList x) (unique_list _) valid (fun v => by
    rw [OrdinaryDegreeTwoDecode.row_eq _ (fun e he => (valid e he).1)]; exact decoded_cap x cap v)
  have city := span.length_eq.trans (List.length_range n)
  change (cities c.paths ++ c.cycles.flatten).length=n at city
  rw [List.length_append] at city
  have space : c.cycles.flatten.length≤n := by omega
  obtain ⟨count,bnd⟩ := rows_fit c.cycles long
  apply rows_spec m fit c (by omega) (count.trans space) (fun u hu => (bnd u hu).trans space)
  intro r hr v hv
  have ins : v∈vertices c := List.mem_append_right _ (List.mem_flatten.mpr ⟨r, hr, hv⟩)
  exact (List.mem_range.mp (span.mem_iff.mp ins)).le

end OrdinaryFactorCompletionBits
#print axioms OrdinaryFactorCompletionBits.rows_spec
#print axioms OrdinaryFactorCompletionBits.partial_two
