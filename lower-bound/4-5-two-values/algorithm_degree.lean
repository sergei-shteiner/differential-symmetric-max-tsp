import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! Two-valued symmetric TSP. Genuine finite counts for a closed zero-edge graph
and a permutation assignment, and the choice of at most two prepaid edges.
All residual prices in the final theorems are measured in half units. -/
namespace BinaryDegree
open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

def degree (g : V → V → Bool) (x : V) := (univ.filter (fun y => g x y)).card

/-- Insert k universal vertices. -/
def join (g : V → V → Bool) (k : ℕ) : V ⊕ Fin k → V ⊕ Fin k → Bool
  | .inl x, .inl y => g x y
  | x, y => decide (x≠y)

theorem degree_old (g : V → V → Bool) (k : ℕ) (x : V) :
    degree (join g k) (.inl x)=degree g x + k := by
  have neigh : (univ.filter (fun y => join g k (.inl x) y)) =
      (univ.filter (fun y => g x y)).disjSum univ := by
    ext y
    cases y <;> simp [join,mem_disjSum]
  simp [degree,neigh]

theorem degree_new (g : V → V → Bool) (k : ℕ) (y : Fin k) :
    degree (join g k) (.inr y)=Fintype.card V+k-1 := by
  have neigh : (univ.filter (fun x => join g k (.inr y) x)) =
      univ.erase (.inr y : V ⊕ Fin k) := by
    ext x
    cases x <;> simp [join,ne_comm]
  simp [degree,neigh,Fintype.card_sum]

def expensive (g : V → V → Bool) (σ : Equiv.Perm V) := univ.filter (fun x => !(g x (σ x)))

/-- Degree-sequence form of Chvátal's Hamiltonicity condition:
at each low degree threshold i, enough vertices have degree at least N-i. -/
def criterion (g : V → V → Bool) :=
  ∀ i : ℕ, 0<i → 2*i < Fintype.card V →
    i ≤ (univ.filter (fun x => degree g x ≤ i)).card →
    i+1 ≤ (univ.filter (fun x => Fintype.card V-i ≤ degree g x)).card

/-- Explicit construction of the at least i+1 high vertices. The distinct
old high vertices come from σ-images of the low vertices whose assignment
arcs are cheap; the remaining high vertices are the new universals. -/
theorem assignment_chvatal (g : V → V → Bool) (σ : Equiv.Perm V)
    (closed : ∀ x y, g x y = true → Fintype.card V-1 ≤ degree g x + degree g y) :
    criterion (join g ((expensive g σ).card+1)) := by
  let b := (expensive g σ).card
  let k := b+1
  let N := Fintype.card V+k
  let G := join g k
  have pop : Fintype.card (V ⊕ Fin k) = N := by simp [N,Fintype.card_sum]
  change criterion G
  intro i ipos small lows
  rw [pop] at small ⊢
  let oldLow := univ.filter (fun x => degree g x+k ≤ i)
  have lowsEq : (univ.filter (fun z : V ⊕ Fin k => degree G z ≤ i)) =
      oldLow.disjSum (∅ : Finset (Fin k)) := by
    ext z
    cases z with
    | inl x => simp [G,oldLow,degree_old,mem_disjSum]
    | inr x =>
      have notlow : ¬(Fintype.card V+k-1 ≤ i) := by dsimp [N] at small; omega
      simp [G,oldLow,degree_new,mem_disjSum,notlow]
      dsimp [k] at notlow; omega
  rw [lowsEq, card_disjSum] at lows
  simp only [card_empty, Nat.add_zero] at lows
  obtain ⟨L,low,lc⟩ := exists_subset_card_eq lows
  let nice := L \ expensive g σ
  have ncount : i ≤ nice.card+b := by
    have eq := card_sdiff_add_card_inter L (expensive g σ)
    have le := card_le_card (inter_subset_right (s₁ := L) (s₂ := expensive g σ))
    dsimp [nice,b]
    omega
  let H := (nice.map σ.toEmbedding).disjSum (univ : Finset (Fin k))
  have highs : H ⊆ univ.filter (fun x => N-i≤degree G x) := by
    intro z hz
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    obtain hx|hy := mem_disjSum.mp hz
    · obtain ⟨v,vm,rfl⟩ := hx
      obtain ⟨x,xm,rfl⟩ := mem_map.mp vm
      have old := (mem_filter.mp (low (mem_sdiff.mp xm).1)).2
      have cheap : g x (σ x)=true := by
        have ne := (mem_sdiff.mp xm).2
        simpa [expensive] using ne
      have cost := closed x (σ x) cheap
      rw [degree_old]
      dsimp [N,k] at *
      change Fintype.card V+(b+1)-i ≤ degree g (σ x)+(b+1)
      omega
    · obtain ⟨y,_,rfl⟩ := hy
      rw [degree_new]
      dsimp [N]; omega
  have count := card_le_card highs
  have size : H.card = nice.card+k := by simp [H]
  rw [size] at count
  exact (show i+1≤nice.card+k by dsimp [k]; omega).trans count

omit [DecidableEq V] in
/-- Chvátal's condition is monotone as edges increase. -/
theorem criterion_mono {g g' : V → V → Bool} (monotone : ∀ v, degree g v≤degree g' v)
    (initial : criterion g) : criterion g' := by
  intro i hi upper count
  have lows : univ.filter (fun x => degree g' x≤i) ⊆ univ.filter (fun x => degree g x≤i) :=
    fun x mem => mem_filter.mpr ⟨mem_univ _, (monotone x).trans (mem_filter.mp mem).2⟩
  have highs : univ.filter (fun x => Fintype.card V-i≤degree g x) ⊆
      univ.filter (fun x => Fintype.card V-i≤degree g' x) :=
    fun x mem => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp mem).2.trans (monotone x)⟩
  exact (initial i hi upper (count.trans (card_le_card lows))).trans (card_le_card highs)

def nonNeighbours (g : V → V → Bool) (v : V) := (univ.filter (fun x => g v x))ᶜ.erase v

theorem card_nonNeighbours (g : V → V → Bool) (v : V) (irr : g v v=false) :
    (nonNeighbours g v).card=Fintype.card V-degree g v-1 := by
  have hm : v ∈ (univ.filter (fun x => g v x))ᶜ := by simp [irr]
  unfold nonNeighbours
  rw [card_erase_of_mem hm, card_compl, degree]

/-- Every saturated graph of positive minimum degree satisfying the
degree-sequence criterion is complete. This gives the combinatorial
heart of the standard Chvátal closure proof without invoking that theorem. -/
theorem saturated_complete (g : V → V → Bool)
    (irr : ∀ v, g v v=false) (sym : ∀ x y, g x y=g y x)
    (degree_pos : ∀ v, 0<degree g v) (cond : criterion g)
    (sat : ∀ x y, x≠y → g x y=false → degree g x+degree g y<Fintype.card V) :
    ∀ a b, a≠b → g a b=true := by
  intro a b ne
  by_contra failure
  have absent : g a b=false := by cases h : g a b <;> simp_all
  let missing := (univ : Finset (V×V)).filter (fun e => e.1≠e.2 ∧ g e.1 e.2=false)
  have nonempty : missing.Nonempty := ⟨(a,b),mem_filter.mpr ⟨mem_univ _,ne,absent⟩⟩
  obtain ⟨⟨u,v⟩,uv,maximal⟩ := exists_max_image missing (fun e => degree g e.1+degree g e.2) nonempty
  have crit (x y : V) (xy : x≠y) (non : g x y=false) (ord : degree g x≤degree g y)
      (mx : ∀ p q, p≠q → g p q=false → degree g p+degree g q≤degree g x+degree g y) : False := by
    have sumlt := sat x y xy non
    have lowSub : nonNeighbours g y ⊆ univ.filter (fun z => degree g z≤degree g x) := by
      intro z hz
      obtain ⟨noty,notadj⟩ := mem_erase.mp hz
      have gyz : g y z=false := by simpa using notadj
      have bound := mx y z (Ne.symm noty) gyz
      exact mem_filter.mpr ⟨mem_univ _,by omega⟩
    have lowcount := card_le_card lowSub
    rw [card_nonNeighbours g y (irr y)] at lowcount
    have many := cond (degree g x) (degree_pos x) (by omega) (by omega)
    have highSub : univ.filter (fun t => Fintype.card V-degree g x ≤ degree g t) ⊆
        univ.filter (fun t => g x t) := by
      intro t mem
      have high := (mem_filter.mp mem).2
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      by_contra bad
      have absent' : g x t=false := by cases h : g x t <;> simp_all
      by_cases same : x=t
      · subst t; omega
      · have bound := mx x t same absent'
        omega
    have small := card_le_card highSub
    change _ ≤ degree g x at small
    omega
  have witness := (mem_filter.mp uv).2
  have mx (x y : V) (ne' : x≠y) (nn : g x y=false) :=
    maximal (x,y) (mem_filter.mpr ⟨mem_univ _,ne',nn⟩)
  rcases le_total (degree g u) (degree g v) with ord|ord
  · exact crit u v witness.1 witness.2 ord mx
  · exact crit v u (Ne.symm witness.1) ((sym v u).trans witness.2) ord
      (fun x y xy nn => (mx x y xy nn).trans_eq (Nat.add_comm _ _))

def complement (g : V → V → Bool) (x y : V) : Bool := decide (x≠y ∧ g x y=false)

theorem degree_complement (g : V → V → Bool) (v : V) (irr : g v v=false) :
    degree (complement g) v=Fintype.card V-degree g v-1 := by
  have hw : univ.filter (fun y => complement g v y) = nonNeighbours g v := by
    ext y
    constructor
    · intro mem
      have z : v≠y ∧ g v y=false := of_decide_eq_true (mem_filter.mp mem).2
      exact mem_erase.mpr ⟨z.1.symm,mem_compl.mpr (fun h => by
        have h' := (mem_filter.mp h).2
        simp [z.2] at h')⟩
    · intro mem
      obtain ⟨ne, hc⟩ := mem_erase.mp mem
      have miss : g v y=false := by simpa using hc
      exact mem_filter.mpr ⟨mem_univ _,decide_eq_true ⟨ne.symm,miss⟩⟩
  unfold degree
  rw [hw]
  exact card_nonNeighbours g v irr

theorem complement_closed (g : V → V → Bool) (irr : ∀ v, g v v=false)
    (saturated : ∀ x y, x≠y → g x y=false → degree g x+degree g y<Fintype.card V) :
    ∀ x y, complement g x y=true →
        Fintype.card V-1≤degree (complement g) x+degree (complement g) y := by
  intro x y adj
  have ⟨xy,missing⟩ : x≠y ∧ g x y=false := of_decide_eq_true adj
  have bound := saturated x y xy missing
  rw [degree_complement g x (irr x),degree_complement g y (irr y)]
  omega

section Projection
variable {W D : Type*}

def oldVertices : List (W ⊕ D) → List W
  | [] => []
  | .inl x :: tail => x :: oldVertices tail
  | .inr _ :: tail => oldVertices tail

def newVertices : List (W ⊕ D) → List D
  | [] => []
  | .inl _ :: tail => newVertices tail
  | .inr d :: tail => d :: newVertices tail

theorem mem_old (L : List (W⊕D)) (v : W) : v∈oldVertices L ↔ Sum.inl v∈L := by
  induction L with
  | nil => simp [oldVertices]
  | cons x L ih => cases x <;> simp [oldVertices,ih]

theorem mem_new (L : List (W⊕D)) (d : D) : d∈newVertices L ↔ Sum.inr d∈L := by
  induction L with
  | nil => simp [newVertices]
  | cons x L ih => cases x <;> simp [newVertices,ih]

theorem project_nodup (L : List (W⊕D)) (h : L.Nodup) :
    (oldVertices L).Nodup ∧ (newVertices L).Nodup := by
  induction L with
  | nil => simp [oldVertices,newVertices]
  | cons x L ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp h
    have ⟨ho,hn⟩ := ih tail
    cases x with
    | inl y => exact ⟨List.nodup_cons.mpr ⟨fun hy => absent ((mem_old L y).mp hy),ho⟩,hn⟩
    | inr z => exact ⟨ho,List.nodup_cons.mpr ⟨fun hz => absent ((mem_new L z).mp hz),hn⟩⟩

def pathCharge {X : Type*} (w : X→X→ℕ) (a : X) : List X → X → ℕ
  | [], z => w a z
  | v::rest, z => w a v + pathCharge w v rest z

def joinPrice (g : W→W→Bool) : W ⊕ D → W ⊕ D → ℕ
  | .inl x, .inl y => if g x y then 0 else 1
  | _, _ => 0

theorem cost_le_one (g : W→W→Bool) (x y : W⊕D) : joinPrice g x y≤1 := by
  cases x <;> cases y <;> simp [joinPrice]
  split <;> omega

theorem replace_start (g : W→W→Bool) (a a' b : W⊕D) (L : List (W⊕D)) :
    pathCharge (joinPrice g) a L b ≤ pathCharge (joinPrice g) a' L b + 1 := by
  cases L with
  | nil => have h := cost_le_one g a b; simp [pathCharge]; omega
  | cons x xs => have h := cost_le_one g a x; simp [pathCharge]; omega

theorem shortcut_price (g : W→W→Bool) (a b : W) (L : List (W⊕D)) :
    pathCharge (fun x y => if g x y then 0 else 1) a (oldVertices L) b ≤
      pathCharge (joinPrice g) (.inl a) L (.inl b) + (newVertices L).length := by
  induction L generalizing a with
  | nil => simp [pathCharge,oldVertices,newVertices,joinPrice]
  | cons v vs ih =>
    cases v with
    | inl x =>
      have h := ih x
      simp only [oldVertices,newVertices,pathCharge,joinPrice]
      omega
    | inr d =>
      have r := replace_start g (.inl a) (.inr d) (.inl b) vs
      have h := ih a
      simp only [oldVertices,newVertices,pathCharge,joinPrice,List.length_cons]
      omega

/-- Delete all k universal vertices from an explicitly given zero-cost
Hamilton cycle. Its projection is a Hamilton cycle of price at most k. -/
theorem erase_universals {k : ℕ} (g : W→W→Bool) (start : W) (tail : List (W ⊕ Fin k))
    (nd : (Sum.inl start::tail).Nodup)
    (covers : ∀ z, z∈Sum.inl start::tail)
    (cheap : pathCharge (joinPrice g) (.inl start) tail (.inl start) = 0) :
    (start::oldVertices tail).Nodup ∧ (∀ w, w∈start::oldVertices tail) ∧
    pathCharge (fun x y => if g x y then 0 else 1) start (oldVertices tail) start ≤ k := by
  have hp := project_nodup (Sum.inl start::tail) nd
  have count := (project_nodup tail (List.nodup_cons.mp nd).2).2.length_le_card
  have cost := shortcut_price g start start tail
  refine ⟨hp.1,fun w => (mem_old (Sum.inl start::tail) w).mpr (covers (.inl w)),?_⟩
  rw [cheap] at cost
  simp only [Fintype.card_fin] at count
  omega

end Projection

/-- If a nonnegative half-integral tour has weight at least one, it contains
a set of at most two edges with total weight at least one. -/
theorem choose_prepaid {E : Type*} [DecidableEq E] (T : Finset E) (price : E → ℕ)
    (whole : 2≤∑ e ∈ T, price e) :
    ∃ F ⊆ T, F.card≤2 ∧ 2≤∑ e ∈ F, price e := by
  classical
  by_cases heavy : ∃ e ∈ T, 2≤price e
  · obtain ⟨e,mem,le⟩ := heavy
    exact ⟨{e},singleton_subset_iff.mpr mem, by simp, by simpa using le⟩
  · let support := T.filter (fun e => price e=1)
    have little (e) (mem : e ∈ T) : price e≤1 := by
      by_contra! no
      exact heavy ⟨e,mem,no⟩
    have eq : (∑ e ∈ T, price e) = support.card := by
      calc
        _ = ∑ e ∈ T, (if price e=1 then 1 else 0 : ℕ) := by
          apply sum_congr rfl
          intro e mem; have l := little e mem
          split <;> omega
        _ = _ := by simp [support]
    have enough : 2≤support.card := eq ▸ whole
    obtain ⟨F,sub,size⟩ := exists_subset_card_eq enough
    refine ⟨F, sub.trans (filter_subset _ _), size.le, ?_⟩
    have all : (∑ e ∈ F, price e) = ∑ _e ∈ F, 1 :=
      sum_congr rfl (fun e he => (mem_filter.mp (sub he)).2)
    simp [all,size]

/-- Shortcut to the final inequality, conditional on bounded-edge contraction
with an ordinary 4/5 approximation on the contracted residual graph.
All integral original tour values are doubled before this arithmetic. -/
theorem restore {m mc M b A R f : ℤ} (monotone : m≤mc) (assignment : mc≤b+1)
    (paid : 2≤f) (contracted : 4*(2*(M-b)-f)≤5*R)
    (lift : R+f≤2*(A-b)) : 4*M+m≤5*A := by omega

/-- If b=M, all tours in the closed instance cost M. Lifting one suffices. -/
theorem zero_residual {m M b A : ℤ} (range : m≤M) (vanish : M=b) (lift : b≤A) :
    4*M+m≤5*A := by omega

/-- The two final branches combined, with the optimum residual edge labels
and the contracted solver/lift interface made explicit. -/
theorem binary_endpoint {E : Type*} [DecidableEq E] (T : Finset E) (price : E→ℕ)
    {m mc M b A : ℤ} (original_range : m≤mc) (closed_range : mc≤M)
    (assignment_lower : b≤mc) (assignment_upper : mc≤b+1)
    (optimal_units : ((∑ e ∈ T, price e : ℕ):ℤ)=2*(M-b))
    (zero_lift : M=b → b≤A)
    (solver : ∀ F ⊆ T, F.card≤2 → ∃ R : ℤ,
      4*(2*(M-b)-((∑ e ∈ F, price e : ℕ):ℤ))≤5*R ∧
        R+((∑ e ∈ F, price e : ℕ):ℤ)≤2*(A-b)) :
    4*M+m≤5*A := by
  by_cases eq : M=b
  · exact zero_residual (original_range.trans closed_range) eq (zero_lift eq)
  · have positive := lt_of_le_of_ne (assignment_lower.trans closed_range) (Ne.symm eq)
    have enough : 2≤∑ e ∈ T, price e := by omega
    obtain ⟨F,sub,fc,paid⟩ := choose_prepaid T price enough
    obtain ⟨R,apx,lift⟩ := solver F sub fc
    exact restore original_range assignment_upper (by exact_mod_cast paid) apx lift

#print axioms assignment_chvatal
#print axioms saturated_complete
#print axioms choose_prepaid
#print axioms erase_universals
#print axioms restore
#print axioms binary_endpoint
end BinaryDegree
