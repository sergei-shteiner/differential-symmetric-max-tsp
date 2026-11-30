import TinyCuts
import WheelProofPeriod
import Mathlib.Data.List.OfFn

/-! Relate the combinatorial small-set estimates to the actual labels and
arc sets of the two periodic checker circles. -/
namespace WheelWords
open Finset TinyCuts WheelProofCuts WheelProofMatching WheelProofCircle WheelProofPeriod

def hit (z : Bool) : List Bool → List Bool → ℕ
  | f::fs, b::bs => bit (f && (z || b)) + hit b fs bs
  | _, _ => 0

theorem hit_append (z : Bool) (fs gs a b : List Bool) (sz : fs.length = a.length) :
    hit z (fs++gs) (a++b) = hit z fs a + hit (nextState z a) gs b := by
  induction fs generalizing a z with
  | nil =>
    have h : a=[] := by simpa using sz.symm
    simp [h,hit,nextState]
  | cons f fs ih =>
    cases a with
    | nil => simp at sz
    | cons c cs => simp only [List.length_cons, Nat.succ.injEq] at sz
                   simp [hit, nextState, ih _ _ sz, Nat.add_assoc]

theorem hit_false (z : Bool) (k : ℕ) (w : List Bool) : hit z (List.replicate k false) w = 0 := by
  induction k generalizing w z with
  | zero => cases w <;> rfl
  | succ k ih => cases w <;> simp [List.replicate_succ, hit, bit, ih]

theorem hit_gap {g : ℕ} (z : Bool) (w : List Bool) (sz : w.length=g) (hg : 0<g) :
    hit z (gap g) w = touchBlock z w := by
  cases w with
  | nil => simp at sz; omega
  | cons a w => simp [gap,hit,hit_false,touchBlock]

theorem credit (z : Bool) (gs : List ℕ) (w : List Bool)
    (sp : ∀ g ∈ gs, g=5 ∨ g=6) (sz : (gs.flatMap gap).length = w.length) :
    5*hit z (gs.flatMap gap) w + 5*bit (nextState z w) ≤
      5*bit z+5*starts z w+onesWord w := by
  induction gs generalizing z w with
  | nil =>
    have hw : w=[] := by simpa using sz.symm
    simp [hw,hit,nextState,starts,onesWord]
  | cons g gs ih =>
    have hg := sp g (by simp)
    have hlen : (gap g).length=g := by rcases hg with rfl|rfl <;> rfl
    let u := w.take g
    let v := w.drop g
    have hlen' : g≤w.length := by simp [List.flatMap_cons, hlen] at sz; omega
    have hu : u.length=g := by simp [u,Nat.min_eq_left hlen']
    have hv : (gs.flatMap gap).length=v.length := by
      simp [List.flatMap_cons,hlen] at sz; simp [v]; omega
    have splitw : u++v=w := List.take_append_drop .. 
    have one := block_credit z u (hu ▸ hg)
    have two := ih (nextState z u) v (fun l hl => sp l (by simp [hl])) hv
    rw [List.flatMap_cons, ←splitw, hit_append _ _ _ _ _ (hlen.trans hu.symm),
      hit_gap _ _ hu (by omega), state_append, starts_append, ones_append]
    omega

private theorem before_tail {m : ℕ} (z : Bool) (f : Fin (m+1) → Bool) (i : Fin m) :
    before z f i.succ = before (f 0) (fun j => f j.succ) i := by
  have he : Fin.cons (f 0) (fun j => f j.succ) = f := by
    funext j; induction j using Fin.cases with | zero => rfl | succ j => rfl
  simpa [he] using before_cons z (f 0) (fun j => f j.succ) i

private theorem last_tail {m : ℕ} (z : Bool) (f : Fin (m+1) → Bool) :
    lastBit z f = lastBit (f 0) (fun j => f j.succ) := by cases m <;> rfl

theorem word_stats {m : ℕ} (f mask : Fin m → Bool) (z : Bool) :
    nextState z (List.ofFn f) = lastBit z f ∧
    onesWord (List.ofFn f) = ∑ i, bit (f i) ∧
    flips z (List.ofFn f) = ∑ i, edgeCut (before z f i) (f i) ∧
    hit z (List.ofFn mask) (List.ofFn f) =
      ∑ i, bit (mask i && (before z f i || f i)) := by
  induction m generalizing z with
  | zero => simp [lastBit, nextState, onesWord, flips, hit]
  | succ m ih =>
    obtain ⟨sl,so,sf,sh⟩ := ih (fun i => f i.succ) (fun i => mask i.succ) (f 0)
    simp only [List.ofFn_succ, nextState, onesWord, flips, hit, Fin.sum_univ_succ,
      before_tail, sl, so, sf, sh, last_tail z f]
    simp [before]

def word {k n : ℕ} (e : Fin k ≃ Slots n) (s : Finset (Slots n)) : List Bool :=
  List.ofFn (labelling e s)

theorem word_injective {k n : ℕ} (e : Fin k ≃ Slots n) : Function.Injective (word e) :=
  List.ofFn_injective.comp (labelling e).injective

def start (w : List Bool) := nextState false w

/-- Any period whose checker gaps have length five or six has the two
inequalities assumed in the minimum internal-matching-pairs count. -/
theorem geometry {k n : ℕ} (e : Fin (k+1) ≃ Slots n) (gs : List ℕ)
    (sp : ∀ g ∈ gs, g=5 ∨ g=6) (mask : Fin (k+1) → Bool)
    (period : List.ofFn mask = gs.flatMap gap) (s : Finset (Slots n)) :
    let a := cycleArcs e (univ.filter (fun i => mask i))
    let w := word e s
    w.length=k+1 ∧ onesWord w=s.card ∧
      directCuts a s=2*starts (start w) w ∧ 5*touches a s ≤ 5*starts (start w) w+s.card := by
  dsimp only
  let f := labelling e s
  let w := List.ofFn f
  let z := f (Fin.last k)
  have zs : start w = z := (word_stats f mask false).1
  have st := word_stats f mask z
  have close : nextState z w=z := st.1
  have hw : w.length=k+1 := List.length_ofFn f
  have ones : onesWord w = s.card := st.2.1.trans (label_card e s)
  have fl := flow z w
  rw [close] at fl
  have direct : directCuts (cycleArcs e (univ.filter fun i => mask i)) s = flips z w := by
    rw [st.2.2.1]
    apply sum_congr rfl
    intro i _
    change edgeCut (f (prev i)) (f i) = edgeCut (before (f (Fin.last k)) f i) (f i)
    rw [before_wrap]
  have contact : touches (cycleArcs e (univ.filter fun i => mask i)) s =
      hit z (List.ofFn mask) w := by
    rw [st.2.2.2]
    apply sum_congr rfl
    intro i _
    simp only [cycleArcs, mem_filter, mem_univ, true_and, decide_eq_true_eq]
    change bit (_ && (f (prev i) || f i)) = bit (_ && (before (f (Fin.last k)) f i || f i))
    simp [before_wrap]
  have hcap := credit z gs w sp (by rw [←period, List.length_ofFn, hw])
  rw [←period,close,ones] at hcap
  change _ ∧ _ ∧ directCuts _ s=2*starts (start w) w ∧ 5*touches _ s ≤ 5*starts (start w) w+s.card
  rw [zs,direct,contact]
  exact ⟨hw,ones,by omega,by omega⟩
def spacings (gs : List ℕ) : ℕ → List ℕ
  | 0 => []
  | a+1 => gs ++ spacings gs a

theorem spacing_period (gs : List ℕ) (a : ℕ) :
    (spacings gs a).flatMap gap = rep (gs.flatMap gap) a := by
  induction a with
  | zero => rfl
  | succ a ih => simp [spacings,rep,List.flatMap_append,ih]

theorem spacing_good (gs : List ℕ) (sp : ∀ g ∈ gs, g=5 ∨ g=6) (a : ℕ) :
    ∀ g ∈ spacings gs a, g=5 ∨ g=6 := by
  induction a with
  | zero => simp [spacings]
  | succ a ih => intro g hg; exact (List.mem_append.mp hg).elim (sp g) (ih g)

theorem geometry65 {n : ℕ} (a : ℕ) (e : Fin (rep wheel65 (a+1)).length ≃ Slots n)
    (s : Finset (Slots n)) :
    let w := word e s
    let A := cycleArcs e (marks (rep wheel65 (a+1)))
    w.length=(rep wheel65 (a+1)).length ∧ onesWord w=s.card ∧
    directCuts A s=2*starts (start w) w ∧ 5*touches A s ≤ 5*starts (start w) w+s.card := by
  let gs := spacings [6,5] (a+1)
  apply geometry (k := (rep wheel65 (a+1)).length-1) e gs
    (spacing_good _ (by simp) _) (rep wheel65 (a+1)).get _ s
  rw [List.ofFn_get, spacing_period]
  rfl

theorem geometry64 {n : ℕ} (a : ℕ) (e : Fin (rep wheel64 (a+1)).length ≃ Slots n)
    (s : Finset (Slots n)) :
    let w := word e s
    let A := cycleArcs e (marks (rep wheel64 (a+1)))
    w.length=(rep wheel64 (a+1)).length ∧ onesWord w=s.card ∧
    directCuts A s=2*starts (start w) w ∧ 5*touches A s ≤ 5*starts (start w) w+s.card := by
  let gs := spacings [6,5,6,5,5] (a+1)
  apply geometry (k := (rep wheel64 (a+1)).length-1) e gs
    (spacing_good _ (by simp) _) (rep wheel64 (a+1)).get _ s
  rw [List.ofFn_get, spacing_period]
  rfl
end WheelWords
