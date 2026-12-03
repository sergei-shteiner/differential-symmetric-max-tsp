import Solver
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Deterministic isolation of distinct bounded edge multiplicities. Only the
bit length of the query grows polynomially. The theorem does not assert which
member of an originally tied family receives the greatest perturbed score. -/
namespace OrdinaryTieBreaking
open BigOperators PathSplice TourAlgorithm FourFifthsSolver

def scale (m : Nat) : Nat := 8 * (m+1) * 4^m
def tag {m : Nat} (e : Fin m) : Nat := 4^e.val
def digits {m : Nat} (x : Fin m → Nat) : Nat := ∑ e, tag e * x e
def bounded {m : Nat} (x : Fin m → Nat) : Prop := ∀ e, x e ≤ 2
def score {m : Nat} (w : Fin m → Int) (x : Fin m → Nat) : Int := ∑ e, w e * (x e : Int)
def perturb {m : Nat} (w : Fin m → Int) (e : Fin m) : Int := (scale m : Int)*w e + (tag e : Int)

private theorem digits_succ {m : Nat} (x : Fin (m+1) → Nat) :
    digits x = x 0 + 4*digits (fun e : Fin m => x e.succ) := by
  unfold digits
  rw [Fin.sum_univ_succ,Finset.mul_sum]
  simp only [tag,Fin.val_zero,pow_zero,one_mul,Fin.val_succ,pow_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem digits_lt {m : Nat} (x : Fin m → Nat) (hx : bounded x) : digits x < 4^m := by
  induction m with
  | zero => simp [digits]
  | succ m ih =>
    have tail := ih (fun e : Fin m => x e.succ) (fun e => hx e.succ)
    have lo := hx 0
    rw [digits_succ,pow_succ]
    omega

theorem digits_injective {m : Nat} (x y : Fin m → Nat) (hx : bounded x) (hy : bounded y)
    (same : digits x = digits y) : x=y := by
  induction m with
  | zero => funext i; exact Fin.elim0 i
  | succ m ih =>
    rw [digits_succ x,digits_succ y] at same
    have lowX := hx 0
    have lowY := hy 0
    have low : x 0 = y 0 := by omega
    have rest := ih (fun e : Fin m => x e.succ) (fun e : Fin m => y e.succ)
      (fun e => hx e.succ) (fun e => hy e.succ) (by omega)
    funext i
    exact Fin.cases low (fun j => congrFun rest j) i

/-- The highest differing coordinate decides the positional tag order. -/
theorem digits_lex {m : Nat} (e : Fin m) (x y : Fin m → Nat) (hx : bounded x) (hy : bounded y)
    (lt : x e < y e) (above : ∀ j, e < j → x j = y j) : digits x < digits y := by
  induction m with
  | zero => exact Fin.elim0 e
  | succ m ih =>
    rw [digits_succ,digits_succ]
    cases e using Fin.cases with
    | zero =>
      have same : (fun j : Fin m => x j.succ) = (fun j : Fin m => y j.succ) :=
        funext (fun j => above j.succ (show 0 < j.val+1 from Nat.succ_pos _))
      rw [same]
      omega
    | succ e =>
      have yes := ih e (fun j : Fin m => x j.succ) (fun j : Fin m => y j.succ)
        (fun j => hx j.succ) (fun j => hy j.succ) lt
        (fun j hj => above j.succ (Fin.succ_lt_succ_iff.mpr hj))
      have lx := hx 0
      have ly := hy 0
      omega

theorem perturbed_score {m : Nat} (w : Fin m → Int) (x : Fin m → Nat) :
    score (perturb w) x = (scale m : Int)*score w x + digits x := by
  unfold score digits perturb
  push_cast
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  ring

private theorem scale_tag_budget (m : Nat) : 5*((m+1)*4^m) < scale m := by
  unfold scale
  have P : 0 < (m+1)*4^m := by positivity
  nlinarith

theorem digits_budget {m : Nat} (x : Fin m → Nat) (hx : bounded x) :
    5*digits x+1 ≤ scale m := by
  have a := scale_tag_budget m
  have b := digits_lt x hx
  have exp : 4^m ≤ (m+1)*4^m := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  omega

theorem strict_preserved {m : Nat} (w : Fin m → Int) (x y : Fin m → Nat)
    (hx : bounded x) (better : score w x < score w y) :
    score (perturb w) x < score (perturb w) y := by
  rw [perturbed_score,perturbed_score]
  have budget := scale_tag_budget m
  have digitsX := digits_lt x hx
  have s : digits x < scale m := by
    have exp : 4^m ≤ (m+1)*4^m := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    omega
  have z : (scale m : Int)*score w x + scale m ≤ (scale m : Int)*score w y := by
    simpa [mul_add] using (mul_le_mul_of_nonneg_left (show score w x+1 ≤ score w y by omega)
      (show 0 ≤ (scale m : Int) by positivity))
  omega

/-- Distinct vectors may represent different maximum matchings, covers, or
doubled half-edge selections. Equal incidence vectors remain indistinguishable. -/
theorem perturbed_injective {m : Nat} (w : Fin m → Int) (x y : Fin m → Nat)
    (hx : bounded x) (hy : bounded y) (eq : score (perturb w) x = score (perturb w) y) : x=y := by
  rcases lt_trichotomy (score w x) (score w y) with l | same | g
  · exact False.elim ((strict_preserved w x y hx l).ne eq)
  · rw [perturbed_score,perturbed_score,same] at eq
    exact digits_injective x y hx hy (by omega)
  · exact False.elim ((strict_preserved w y x hy g).ne eq.symm)

private theorem recover (s bonusA bonusB A B : Int) (s0 : 0 ≤ s)
    (bound : 5*bonusA < s) (nonneg : 0 ≤ bonusB)
    (h : 4*(s*B+bonusB) ≤ 5*(s*A+bonusA)) : 4*B ≤ 5*A := by
  by_contra! worse
  have step := mul_le_mul_of_nonneg_left (show 5*A+1 ≤ 4*B by omega) s0
  linarith

theorem recover_score {m : Nat} (w : Fin m → Int) (a b : Fin m → Nat) (ha : bounded a)
    (h : 4*score (perturb w) b ≤ 5*score (perturb w) a) : 4*score w b ≤ 5*score w a := by
  rw [perturbed_score,perturbed_score] at h
  have bound := digits_lt a ha
  have enough := scale_tag_budget m
  have exp : 4^m ≤ (m+1)*4^m := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  exact recover _ _ _ _ _ (by positivity) (by omega) (by positivity) h

private theorem scale_bits (m : Nat) : scale m ≤ 2^(3*m+3) := by
  have small : m+1 ≤ 2^m := by
    induction m with
    | zero => decide
    | succ m ih => rw [pow_succ]; omega
  have four : 4^m = 2^(2*m) := by rw [pow_mul]; norm_num
  have mult := Nat.mul_le_mul_right (4^m) (Nat.mul_le_mul_left 8 small)
  calc scale m ≤ 8*2^m*4^m := mult
       _ = 2^(3*m+3) := by
         rw [four,show (8:Nat)=2^3 by decide,←pow_add,←pow_add]
         congr 1; omega

/-- A nonnegative input price below 2^bits remains representable in at most
bits+3m+3 bits. Each tag and the scale are computed by powers of fixed bases. -/
theorem query_bits {m bits : Nat} (w : Fin m → Int) (e : Fin m)
    (nn : 0 ≤ w e) (cap : w e < (2: Int)^bits) :
    0 ≤ perturb w e ∧ perturb w e < (2:Int)^(bits+3*m+3) := by
  have tagLt : tag e < scale m := by
    have t : tag e ≤ 4^m := Nat.pow_le_pow_right (by decide) e.isLt.le
    have exp : 4^m ≤ (m+1)*4^m := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have s := scale_tag_budget m
    omega
  have powBound : (scale m : Int) ≤ (2:Int)^(3*m+3) := by exact_mod_cast scale_bits m
  have one : w e+1 ≤ (2:Int)^bits := by omega
  have a := mul_le_mul_of_nonneg_left one (show 0 ≤ (scale m : Int) by positivity)
  have b := mul_le_mul_of_nonneg_right powBound (show 0 ≤ (2:Int)^bits by positivity)
  refine ⟨by unfold perturb; positivity,?_⟩
  unfold perturb
  rw [show bits+3*m+3 = (3*m+3)+bits by omega,pow_add]
  rw [mul_add,mul_one] at a
  omega

/-- Use the upper-triangular slots of an n-by-n table to label undirected
edges. A diagonal query is harmless and receives its own slot. -/
def slot (n i j : Nat) := n*min i j + max i j
def cityTag (n i j : Nat) : Int :=
  if h : slot n i j < n*n then (tag (⟨slot n i j,h⟩ : Fin (n*n)) : Int) else 0
def cityQuery (n : Nat) (w : Weights) : Weights :=
  fun i j => (scale (n*n) : Int)*w i j + cityTag n i j

private theorem slot_sym (n i j : Nat) : slot n i j = slot n j i := by
  simp [slot,min_comm,max_comm]

theorem cityQuery_symmetric (n : Nat) (w : Weights) (sym : ∀ i j, w i j=w j i) (i j : Nat) :
    cityQuery n w i j = cityQuery n w j i := by simp [cityQuery,cityTag,slot_sym n i j,sym i j]

private theorem cityTag_bound (n i j : Nat) : 0 ≤ cityTag n i j ∧ cityTag n i j ≤ (4:Int)^(n*n) := by
  unfold cityTag
  split
  · rename_i h
    exact ⟨by positivity,by exact_mod_cast Nat.pow_le_pow_right (by decide : 0<4) h.le⟩
  · exact ⟨le_rfl,by positivity⟩

theorem cityQuery_nonnegative (n : Nat) (w : Weights) (nn : ∀ i j, 0 ≤ w i j) (i j : Nat) :
    0 ≤ cityQuery n w i j := add_nonneg (mul_nonneg (by positivity) (nn i j)) (cityTag_bound ..).1

def readCity (n : Nat) (w : Weights) (e : Fin (n*n)) := w (e.val/n) (e.val%n)

/-- A city-edge vector uses only upper-triangular entries, so the two
orientations of an undirected edge always name the same coordinate. -/
def Canonical {n : Nat} (x : Fin (n*n) → Nat) := ∀ e, e.val%n < e.val/n → x e=0

def Separated (n : Nat) (w : Weights) := ∀ a b : Fin (n*n) → Nat,
  bounded a → bounded b → Canonical a → Canonical b →
  score (readCity n w) a = score (readCity n w) b → a=b

private theorem canonical_score (n : Nat) (w : Weights) (x : Fin (n*n) → Nat) (ok : Canonical x) :
    score (readCity n (cityQuery n w)) x = score (perturb (readCity n w)) x := by
  apply Finset.sum_congr rfl
  intro e _
  by_cases lo : e.val/n ≤ e.val%n
  · have id : slot n (e.val/n) (e.val%n) = e.val := by
      rw [slot,min_eq_left lo,max_eq_right lo,Nat.div_add_mod]
    simp [readCity,cityQuery,cityTag,id,e.isLt,perturb,tag]
  · simp [ok e (by omega)]

theorem cityQuery_strict (n : Nat) (w : Weights) (x y : Fin (n*n) → Nat)
    (hx : bounded x) (cx : Canonical x) (cy : Canonical y)
    (lt : score (readCity n w) x < score (readCity n w) y) :
    score (readCity n (cityQuery n w)) x < score (readCity n (cityQuery n w)) y := by
  rw [canonical_score n w x cx,canonical_score n w y cy]
  exact strict_preserved _ x y hx lt

theorem cityQuery_separated (n : Nat) (w : Weights) : Separated n (cityQuery n w) := by
  intro a b ha hb ca cb eq
  rw [canonical_score n w a ca,canonical_score n w b cb] at eq
  exact perturbed_injective _ _ _ ha hb eq

theorem cityQuery_bits (n bits : Nat) (w : Weights) (i j : Nat)
    (nn : 0 ≤ w i j) (cap : w i j < (2:Int)^bits) :
    0 ≤ cityQuery n w i j ∧ cityQuery n w i j < (2:Int)^(bits+3*(n*n)+3) := by
  unfold cityQuery cityTag
  split
  · rename_i h
    exact query_bits (fun _ : Fin (n*n) => w i j) ⟨slot n i j,h⟩ nn cap
  · simp only [add_zero]
    have s : (scale (n*n) : Int) ≤ (2:Int)^(3*(n*n)+3) := by exact_mod_cast scale_bits (n*n)
    have pos : 0 < (scale (n*n) : Int) := by unfold scale; positivity
    have mul := mul_lt_mul_of_pos_left cap pos
    have top := mul_le_mul_of_nonneg_right s (show 0 ≤ (2:Int)^bits by positivity)
    rw [show bits+3*(n*n)+3=(3*(n*n)+3)+bits by omega,pow_add]
    exact ⟨mul_nonneg pos.le nn,mul.trans_le top⟩

private theorem tour_split (n : Nat) (w : Weights) (vs : List Nat) :
    cycleCost (cityQuery n w) vs = (scale (n*n) : Int)*cycleCost w vs + cycleCost (cityTag n) vs := by
  have move (a z : Nat) (rest : List Nat) : walk (cityQuery n w) a rest z =
      (scale (n*n) : Int)*walk w a rest z + walk (cityTag n) a rest z := by
    induction rest generalizing a with
    | nil => rfl
    | cons b rest ih =>
      rw [walk,walk,walk,ih]
      unfold cityQuery
      ring
  cases vs with
  | nil => simp [cycleCost]
  | cons a xs => exact move a a xs

private theorem tour_tag (n : Nat) (vs : List Nat) : 0 ≤ cycleCost (cityTag n) vs ∧
    cycleCost (cityTag n) vs ≤ (vs.length:Int)*(4:Int)^(n*n) := by
  have path (a z : Nat) (xs : List Nat) : 0 ≤ walk (cityTag n) a xs z ∧
      walk (cityTag n) a xs z ≤ ((xs.length:Int)+1)*(4:Int)^(n*n) := by
    induction xs generalizing a with
    | nil => simpa [walk] using cityTag_bound n a z
    | cons b xs ih =>
      obtain ⟨p,q⟩ := ih b
      obtain ⟨s,t⟩ := cityTag_bound n a b
      simp only [walk,List.length_cons,Nat.cast_add,Nat.cast_one]
      constructor
      · exact add_nonneg s p
      · linarith
  cases vs with
  | nil => simp [cycleCost]
  | cons a xs => simpa [cycleCost] using path a a xs

/-- Whole-tour weight can only increase beyond the scaled original
weight when nonnegative lexicographic tags are added. -/
theorem tour_price_floor (n : Nat) (w : Weights) (t : List Nat) :
    (scale (n*n) : Int)*cycleCost w t ≤ cycleCost (cityQuery n w) t := by
  rw [tour_split]; exact le_add_of_nonneg_right (tour_tag n t).1

theorem recover_tour (n : Nat) (w : Weights) (a b : Tour (List.range n))
    (h : 4*cycleCost (cityQuery n w) b.val ≤ 5*cycleCost (cityQuery n w) a.val) :
    4*cycleCost w b.val ≤ 5*cycleCost w a.val := by
  rw [tour_split,tour_split] at h
  have ⟨_,ub⟩ := tour_tag n a.val
  have len := a.property.length_eq
  rw [List.length_range] at len
  rw [len] at ub
  have base : n ≤ n*n+1 := by cases n with | zero => decide | succ n => nlinarith
  have exp := Nat.mul_le_mul_right (4^(n*n)) base
  have enough := scale_tag_budget (n*n)
  have fine : 5*((n:Int)*(4:Int)^(n*n)) < (scale (n*n) : Int) := by
    exact_mod_cast (show 5*(n*4^(n*n)) < scale (n*n) by omega)
  exact recover _ _ _ _ _ (by positivity) (by linarith) (tour_tag n b.val).1 h

/-- An ordinary oracle needs its guarantee only on separated matrices. One
perturbed query returns the same tour, evaluated on the original instance. -/
def withTieBreaking (oracle : Ordinary) : Ordinary := fun vs w => oracle vs (cityQuery vs.length w)

theorem ordinary_of_separated (oracle : Ordinary)
    (onSeparated : ∀ n w, 3 ≤ n → (∀ i j, w i j = w j i) → (∀ i j, 0 ≤ w i j) → Separated n w →
      4*cycleCost w (exact w (List.range n)).val ≤ 5*cycleCost w (oracle (List.range n) w).val) :
    OrdinaryGuarantee (withTieBreaking oracle) := by
  intro n w hn sym nn
  let q := cityQuery n w
  have good := onSeparated n q hn (cityQuery_symmetric n w sym) (cityQuery_nonnegative n w nn)
    (cityQuery_separated n w)
  have opt := exact_max q (List.range n) (exact w (List.range n))
  have lift := recover_tour n w (oracle _ q) (exact w (List.range n)) (by
    change 4*cycleCost q (exact w (List.range n)).val ≤ 5*cycleCost q (oracle (List.range n) q).val
    omega)
  simpa [withTieBreaking,q] using lift

end OrdinaryTieBreaking
#print axioms OrdinaryTieBreaking.perturbed_injective
#print axioms OrdinaryTieBreaking.strict_preserved
#print axioms OrdinaryTieBreaking.recover_score
#print axioms OrdinaryTieBreaking.query_bits
#print axioms OrdinaryTieBreaking.cityQuery_separated
#print axioms OrdinaryTieBreaking.cityQuery_bits
#print axioms OrdinaryTieBreaking.recover_tour
#print axioms OrdinaryTieBreaking.ordinary_of_separated

#print axioms OrdinaryTieBreaking.digits_lex

#print axioms OrdinaryTieBreaking.digits_budget
#print axioms OrdinaryTieBreaking.cityQuery_strict
