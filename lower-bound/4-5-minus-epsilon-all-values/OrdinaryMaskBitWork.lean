import OrdinaryParityBitWork

/-! Locating vertices in the cycle cover, masking prices inside a block
and retaining only cross-block matching edges. Natural labels are compared
by explicit constructor traversal, including the missing-block sentinel. -/
namespace OrdinaryMaskBitWork
open OrdinaryTourBitWork OrdinaryTransferMatchings
open private cityEq cityEq_spec from OrdinaryTourBitWork
open private eq_cost from OrdinaryParityBitWork

private def contains (v : Nat) : List Nat → Bool × Nat
  | [] => (false,1)
  | a::as =>
    let e := cityEq v a
    if e.1 then (true,e.2+2)
    else let t := contains v as; (t.1,t.2+e.2+2)

private theorem member_spec (v : Nat) (as : List Nat) :
    (contains v as).1=decide (v∈as) ∧ (contains v as).2≤1+as.length*(2*v+4) := by
  induction as with
  | nil => simp [contains]
  | cons a as ih =>
    have c := eq_cost v a
    by_cases h : v=a
    · subst a
      simp [contains,cityEq_spec,Nat.add_mul]
      omega
    · simp [contains,cityEq_spec,h,ih.1,Nat.add_mul]
      omega

def owner (v : Nat) : List (List Nat) → Nat × Nat
  | [] => (0,1)
  | a::as =>
    let c := contains v a
    if c.1 then (0,c.2+2)
    else let t := owner v as; (t.1+1,t.2+c.2+3)

def ownerBudget (H rows cities : Nat) := 1+4*rows+cities*(2*H+4)

theorem owner_spec (v : Nat) (as : List (List Nat)) :
    (owner v as).1=blockOf as v ∧ (owner v as).1≤as.length ∧
    (owner v as).2≤ownerBudget v as.length as.flatten.length := by
  induction as with
  | nil => simp [owner,blockOf,ownerBudget]
  | cons a as ih =>
    have ⟨eq,c⟩ := member_spec v a
    have old := ih.2.2
    unfold ownerBudget at old ⊢
    by_cases mem : v∈a
    · simp [owner,eq,mem,blockOf,List.findIdx_cons,List.length_append,Nat.add_mul]
      omega
    · simp only [owner,eq,decide_eq_false_iff_not.mpr mem,Bool.false_eq_true,if_false,
        blockOf,List.findIdx_cons,List.length_cons,List.flatten_cons,List.length_append,
        Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
      exact ⟨congrArg (·+1) ih.1,by omega,by nlinarith only [old,c]⟩

def sameBlock (rs : List (List Nat)) (a b : Nat) : Bool × Nat :=
  let u := owner a rs
  let v := owner b rs
  let same := cityEq u.1 v.1
  (same.1,u.2+v.2+same.2+2)

def testBudget (H rows cities : Nat) := 2*ownerBudget H rows cities+2*(rows+1)+2

theorem same_spec (rs : List (List Nat)) (a b H R V : Nat) (small : rs.length≤R)
    (city : rs.flatten.length≤V) (av : a≤H) (bv : b≤H) :
    (sameBlock rs a b).1=decide (blockOf rs a=blockOf rs b) ∧
    (sameBlock rs a b).2≤testBudget H R V := by
  have u := owner_spec a rs
  have v := owner_spec b rs
  have c := eq_cost (owner a rs).1 (owner b rs).1
  have mono {k : Nat} (h : k≤H) : ownerBudget k rs.length rs.flatten.length ≤ ownerBudget H R V := by
    unfold ownerBudget; gcongr
  have x := u.2.2.trans (mono av)
  have y := v.2.2.trans (mono bv)
  simp only [sameBlock,cityEq_spec,u.1,v.1]
  rw [u.1,v.1] at c
  have lab := u.1 ▸ u.2.1
  exact ⟨True.intro,by unfold testBudget; omega⟩

def maskedRead (m : Matrix) (rs : List (List Nat)) (a b : Nat) : CenterBitDistances.Number × Nat :=
  let eq := sameBlock rs a b
  if eq.1 then (CenterBitDistances.zero,eq.2+2)
  else let e := read m a b; (e.1,eq.2+e.2+2)

theorem masked_spec (m : Matrix) {n B : Nat} (fit : Fits m n B) (rs : List (List Nat)) (a b H R V : Nat)
    (small : rs.length≤R) (city : rs.flatten.length≤V) (av : a≤H) (bv : b≤H) :
    CenterBitDistances.val (maskedRead m rs a b).1=masked rs (weights m) a b ∧
    CenterBitDistances.width (maskedRead m rs a b).1≤B ∧
    (maskedRead m rs a b).2≤testBudget H R V+4*n+7 := by
  obtain ⟨eq,c⟩ := same_spec rs a b H R V small city av bv
  obtain ⟨sz,p⟩ := read_bound m fit a b
  simp only [maskedRead,eq,decide_eq_true_eq,masked]
  split <;> first | exact ⟨rfl,Nat.zero_le _,by omega⟩ | exact ⟨rfl,sz,by omega⟩

def keepOutside (rs : List (List Nat)) : List (Nat×Nat) → List (Nat×Nat) × Nat
  | [] => ([],1)
  | e::es =>
    let b := sameBlock rs e.1 e.2
    let rest := keepOutside rs es
    (if b.1 then rest.1 else e::rest.1,b.2+rest.2+3)

theorem outside_spec (rs : List (List Nat)) (es : List (Nat×Nat)) (H R V : Nat)
    (small : rs.length≤R) (city : rs.flatten.length≤V) (labels : ∀e∈es,e.1≤H ∧ e.2≤H) :
    (keepOutside rs es).1=outside rs es ∧ (keepOutside rs es).2≤1+es.length*(testBudget H R V+3) := by
  induction es with
  | nil => simp [keepOutside,outside]
  | cons e es ih =>
    obtain ⟨a,b⟩ := labels e (.head _)
    obtain ⟨eq,c⟩ := same_spec rs e.1 e.2 H R V small city a b
    obtain ⟨er,cost⟩ := ih (fun z hz => labels z (.tail _ hz))
    by_cases h : blockOf rs e.1=blockOf rs e.2 <;>
      simp [keepOutside,eq,er,outside,List.filter_cons,h,Nat.add_mul] <;> omega

end OrdinaryMaskBitWork
#print axioms OrdinaryMaskBitWork.owner_spec
#print axioms OrdinaryMaskBitWork.masked_spec
#print axioms OrdinaryMaskBitWork.outside_spec
