import LayerAverage

/-! Conditional loads and their effect on the edge marginals of the actual
layered matching. Prices do not enter these finite-probability estimates. -/
namespace LayerLoad
open Finset LayerAverage LayerMatching
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V] {L : Nat}

def eligibleWeight (P : V → V → ℚ) (x : V → Fin L) (i j : V) : ℚ :=
  if (x i).val+1 = (x j).val then (L : ℚ)*P i j else 0

def load (p : V → ℚ) (u : Fin L) (x : V → Fin L) : ℚ :=
  ∑ k, p k * ((L : ℚ) * if x k = u then 1 else 0)

omit [DecidableEq V] in
private theorem centered_load (p : V → ℚ) (row : ∑ k, p k = 1)
    (u : Fin L) (x : V → Fin L) :
    load p u x - 1 = ∑ k, p k * centered k u x := by
  simp only [load, centered, Fintype.card_fin, mul_sub, mul_one, sum_sub_distrib, row]

/-- Pin the source and its proposed partner to prescribed layers. The
conditioned load contains a deterministic bias and an unconditioned sum
of centered independent variables with the partner removed. -/
theorem conditional_overload (p : V → ℚ) (nn : ∀ k, 0 ≤ p k)
    (row : ∑ k, p k = 1) (cap : ∀ k, (L : ℚ)^5*p k ≤ 1/16)
    (large : 4 ≤ L) (i j : V) (ne : i ≠ j) (diag : p i = 0) (t u : Fin L) :
    (L : ℚ)^2 * avg (fun x => max 0 (load p u (setAt (setAt x j u) i t) - 1)) ≤ 1/2 := by
  classical
  letI : Nonempty (Fin L) := ⟨t⟩
  let l : ℚ := L
  let b := (l-1)*p j
  let q (k : V) := if k = j then 0 else p k
  let Y (x : V → Fin L) := ∑ k, q k * centered k u x
  have l1 : 1 ≤ l := by dsimp [l]; exact_mod_cast (show 1 ≤ L by omega)
  have l0 : 0 ≤ l := by linarith
  have b0 : 0 ≤ b := mul_nonneg (by linarith) (nn _)
  have id (x : V → Fin L) : load p u (setAt (setAt x j u) i t) - 1 = b + Y x := by
    rw [centered_load p row]
    have each (k : V) : p k * centered k u (setAt (setAt x j u) i t) =
        (if k = j then b else 0) + q k * centered k u x := by
      by_cases kj : k = j
      · subst k; simp [centered, setAt, Ne.symm ne, b, q, l, mul_comm]
      · by_cases ki : k = i
        · subst k; simp [q, diag, ne]
        · simp [q, centered, setAt, kj, ki]
    simp only [each, sum_add_distrib, sum_ite_eq', mem_univ, if_true, Y]
  have sq : l^5*(∑ k, (q k)^2) ≤ 1/16 := by
    calc l^5*(∑ k, (q k)^2) = ∑ k, l^5*(q k)^2 := mul_sum ..
         _ ≤ ∑ k, (1/16 : ℚ)*p k := by
           apply sum_le_sum; intro k _
           by_cases kj : k=j
           · simp [q,kj,nn]
           · simpa [q,kj,pow_two,mul_assoc] using mul_le_mul_of_nonneg_right (cap k) (nn k)
         _ = 1/16 := by rw [← mul_sum, row, mul_one]
  have lsq : l^2*(l-1) ≤ l^5 := by
    calc l^2*(l-1) ≤ l^2*l := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg l)
         _ = l^3 := by ring
         _ ≤ l^5 := pow_le_pow_right₀ l1 (by decide)
  have lfour : l^4*(l-1) ≤ l^5 := by
    calc l^4*(l-1) ≤ l^4*l := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
         _ = l^5 := by ring
  have bias : l^2*b ≤ 1/16 := by
    unfold b
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right lsq (nn j)).trans (cap j)
  have var : avg (fun x => (Y x)^2) = (l-1)*∑ k, (q k)^2 := by
    simpa [Y,l] using weighted_variance u q
  have varbd : l^4*((l-1)*∑ k, (q k)^2) ≤ 1/16 := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right lfour (sum_nonneg (fun _ _ => sq_nonneg _))).trans sq
  have pt (x : V → Fin L) : l^2*max 0 (b+Y x) ≤ l^2*b + (l^4*(Y x)^2+1/4) := by
    have capY : l^2*Y x ≤ l^4*(Y x)^2+1/4 := by nlinarith [sq_nonneg (l^2*Y x-1/2)]
    rcases le_total 0 (b+Y x) with h | h
    · rw [max_eq_right h, mul_add]; linarith
    · rw [max_eq_left h, mul_zero]; positivity
  have av := mono_avg pt
  simp only [avg_add, avg_const, avg_mul, var] at av
  simp only [id]
  change l^2*avg (fun x => max 0 (b+Y x)) ≤ _
  linarith

private theorem two_pins (i j : V) (ne : i ≠ j) (t u : Fin L)
    (f : (V → Fin L) → ℚ) :
    (L : ℚ)^2 * avg (fun x => if x i = t then (if x j = u then f x else 0) else 0) =
    avg (fun x => f (setAt (setAt x j u) i t)) := by
  have ha := pin i t (fun x => if x j = u then f x else 0)
  have hb := pin j u (fun x => f (setAt x i t))
  simp only [Fintype.card_fin] at ha hb
  have eq (x : V → Fin L) : setAt x i t j = x j := if_neg ne.symm
  simp only [eq] at ha
  rw [pow_two, mul_assoc, ha, hb]

omit [Fintype V] in
private theorem commute (x : V → Fin L) (i j : V) (ne : i ≠ j) (t u : Fin L) :
    setAt (setAt x j u) i t = setAt (setAt x i t) j u := by
  funext k
  by_cases a : k=i
  · subst k; simp [setAt,ne]
  · by_cases b : k=j <;> simp [setAt,a,b,ne.symm]

private theorem edge_pair (P : V → V → ℚ) (nn : ∀ i j, 0 ≤ P i j)
    (sym : ∀ i j, P i j = P j i) (row : ∀ i, ∑ j, P i j = 1)
    (diag : ∀ i, P i i = 0) (cap : ∀ i j, (L : ℚ)^5 * P i j ≤ 1/16)
    (large : 4 ≤ L) (i j : V) (ne : i ≠ j) (t u : Fin L) (succ : t.val+1=u.val) :
    let a := fun x => scaledEdge (eligibleWeight P x) i j
    (L : ℚ) * P i j * (1 - 1/(L : ℚ)^2) ≤ (L : ℚ)^2 *
      avg (fun x => if x i = t then (if x j = u then a x else 0) else 0) := by
  classical
  letI : Nonempty (Fin L) := ⟨t⟩
  let w (x : V → Fin L) := setAt (setAt x j u) i t
  let posR x := max 0 (load (P i) u (w x)-1)
  let posC x := max 0 (load (P j) t (w x)-1)
  let c := (L : ℚ)*P i j
  have cpos : 0 ≤ c := mul_nonneg (by positivity) (nn i j)
  have lpos : (0 : ℚ) < L := by exact_mod_cast (show 0 < L by omega)
  have hr := conditional_overload (P i) (nn i) (row i) (cap i) large i j ne (diag i) t u
  have hc := conditional_overload (P j) (nn j) (row j) (cap j) large j i ne.symm (diag j) u t
  have rc : avg posR + avg posC ≤ 1/(L : ℚ)^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos lpos)).2
    change (avg posR + avg posC) * (L : ℚ)^2 ≤ 1
    have hc' : (L : ℚ)^2 * avg posC ≤ 1/2 := by
      simpa only [posC,w,commute _ i j ne] using hc
    change (L : ℚ)^2*avg posR ≤ _ at hr
    linarith
  have sel (x : V → Fin L) : w x i = t ∧ w x j = u := by simp [w,setAt,ne.symm]
  have rload (x : V → Fin L) : (∑ k, eligibleWeight P (w x) i k) = load (P i) u (w x) := by
    apply sum_congr rfl
    intro k _
    have iff : (w x i).val+1=(w x k).val ↔ w x k=u := by rw [(sel x).1,succ]; exact ⟨fun h => Fin.ext h.symm,fun h => by rw [h]⟩
    unfold eligibleWeight
    by_cases h : w x k=u
    · rw [if_pos (iff.mpr h),if_pos h]; ring
    · rw [if_neg (mt iff.mp h),if_neg h]; ring
  have cload (x : V → Fin L) : (∑ k, eligibleWeight P (w x) k j) = load (P j) t (w x) := by
    apply sum_congr rfl
    intro k _
    have iff : (w x k).val+1=(w x j).val ↔ w x k=t := by
      rw [(sel x).2,← succ]; exact ⟨fun h => Fin.ext (by omega), fun h => by rw [h]⟩
    unfold eligibleWeight
    by_cases h : w x k=t
    · rw [if_pos (iff.mpr h),if_pos h,sym k j]; ring
    · rw [if_neg (mt iff.mp h),if_neg h]; ring
  have pw (x : V → Fin L) :
      c * (1 + ((-1)*posR x + (-1)*posC x)) ≤ scaledEdge (eligibleWeight P (w x)) i j := by
    have eg : eligibleWeight P (w x) i j = c := by simp [eligibleWeight,(sel x).1,(sel x).2,succ,c]
    have h := edge_loss (eligibleWeight P (w x)) i j (eg ▸ cpos)
    rw [eg,rload,cload] at h
    simpa [posR,posC,sub_eq_add_neg,add_assoc] using h
  have app := mono_avg pw
  simp only [avg_mul, avg_add, avg_const] at app
  dsimp only
  rw [two_pins i j ne]
  apply le_trans _ app
  exact mul_le_mul_of_nonneg_left (by linarith) cpos

/-- Each directed edge receives its share of the total expected matching
mass; only consecutive layer pairs contribute. -/
theorem edge_average (P : V → V → ℚ) (nn : ∀ i j, 0 ≤ P i j)
    (sym : ∀ i j, P i j = P j i) (row : ∀ i, ∑ j, P i j = 1)
    (diag : ∀ i, P i i = 0) (cap : ∀ i j, (L : ℚ)^5 * P i j ≤ 1/16)
    (large : 4 ≤ L) (i j : V) :
    ((L : ℚ)-1)/(L : ℚ) * (1-1/(L : ℚ)^2) * P i j ≤
      avg (fun x : V → Fin L => scaledEdge (eligibleWeight P x) i j) := by
  classical
  let cur (t : Fin (L-1)) : Fin L := ⟨t.val, by omega⟩
  let nxt (t : Fin (L-1)) : Fin L := ⟨t.val+1, by omega⟩
  let a (x : V → Fin L) := scaledEdge (eligibleWeight P x) i j
  let g (t : Fin (L-1)) (x : V → Fin L) :=
    if x i = cur t then (if x j = nxt t then a x else 0) else 0
  have lpos : (0 : ℚ) < L := by exact_mod_cast (show 0 < L by omega)
  have pos (x : V → Fin L) : 0 ≤ a x := by
    apply div_nonneg _ (le_trans zero_le_one (le_max_left ..))
    unfold eligibleWeight
    split <;> first | exact mul_nonneg lpos.le (nn ..) | rfl
  by_cases eq : i = j
  · subst j; rw [diag,mul_zero]; exact div_nonneg (sum_nonneg (fun x _ => pos x)) (by positivity)
  have each (x : V → Fin L) : ∑ t, g t x ≤ a x := by
    by_cases h : (x i).val < L-1
    · let k : Fin (L-1) := ⟨(x i).val,h⟩
      rw [sum_eq_single k]
      · simp only [g]; split <;> first | (split <;> first | rfl | exact pos x) | exact pos x
      · intro t _ nt
        have no : x i ≠ cur t := fun ht => nt (Fin.ext (congrArg Fin.val ht).symm)
        simp [g,no]
      · simp
    · have none (t : Fin (L-1)) : x i ≠ cur t := by
        intro e
        have : (x i).val = t.val := congrArg Fin.val e
        omega
      simpa [g,none] using pos x
  have total := mono_avg each
  rw [avg_sum] at total
  have bound := sum_le_sum (s := (univ : Finset (Fin (L-1)))) (fun t _ =>
    edge_pair P nn sym row diag cap large i j eq (cur t) (nxt t) rfl)
  change _ ≤ ∑ t, (L : ℚ)^2 * avg (g t) at bound
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at bound
  rw [Nat.cast_sub (by omega : 1 ≤ L),Nat.cast_one] at bound
  apply (le_trans _ total)
  apply (le_of_mul_le_mul_left _ (sq_pos_of_pos lpos))
  convert bound using 1
  · field_simp
    ring
  · exact mul_sum ..

/-- Outgoing and incoming normalized fractional mass at any fixed vertex,
averaged over the actual uniform labelings. -/
theorem incident_average (P : V → V → ℚ) (nn : ∀ i j, 0 ≤ P i j)
    (sym : ∀ i j, P i j = P j i) (row : ∀ i, ∑ j, P i j = 1)
    (diag : ∀ i, P i i = 0) (cap : ∀ i j, (L : ℚ)^5 * P i j ≤ 1/16)
    (large : 4 ≤ L) (i : V) :
    let target := ((L : ℚ)-1)/(L : ℚ) - 1/(L : ℚ)^2
    (target ≤ avg (fun x : V → Fin L => ∑ j, scaledEdge (eligibleWeight P x) i j)) ∧
    (target ≤ avg (fun x : V → Fin L => ∑ j, scaledEdge (eligibleWeight P x) j i)) := by
  let c := ((L : ℚ)-1)/(L : ℚ) * (1-1/(L : ℚ)^2)
  have lh : (0 : ℚ) < L := by exact_mod_cast (show 0 < L by omega)
  have frac : ((L : ℚ)-1)/(L : ℚ) ≤ 1 := (div_le_one lh).mpr (by linarith)
  have budget : ((L : ℚ)-1)/(L : ℚ)-1/(L : ℚ)^2 ≤ c := by
    have := mul_le_mul_of_nonneg_right frac (show 0 ≤ 1/(L : ℚ)^2 by positivity)
    dsimp [c]; linarith
  have col : ∑ j, P j i = 1 := by simpa only [sym _ i] using row i
  constructor
  · rw [avg_sum]
    have h := sum_le_sum (s := univ) (fun j _ => edge_average P nn sym row diag cap large i j)
    change ∑ j, c*P i j ≤ _ at h
    rw [← mul_sum, row, mul_one] at h
    exact budget.trans h
  · rw [avg_sum]
    have h := sum_le_sum (s := univ) (fun j _ => edge_average P nn sym row diag cap large j i)
    change ∑ j, c*P j i ≤ _ at h
    rw [← mul_sum, col, mul_one] at h
    exact budget.trans h

end LayerLoad
#print axioms LayerLoad.conditional_overload
#print axioms LayerLoad.edge_average
#print axioms LayerLoad.incident_average
