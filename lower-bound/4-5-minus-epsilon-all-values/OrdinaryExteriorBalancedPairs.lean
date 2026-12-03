import OrdinaryExteriorPaletteColors
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Bounded local bipartite edge-colouring. An occurrence has two independent
labels (port group and neighbouring block). Each colour must be a matching
of size at most two. Parallel physical copies get distinct occurrence IDs. -/
namespace OrdinaryExteriorBalancedPairs
open Finset
open scoped BigOperators
variable {n k : Nat}

abbrev Coloring (n k : Nat) := Fin n → Fin k

def fiber (c : Coloring n k) (i : Fin k) := univ.filter (fun e => c e=i)

def Proper (L R : Fin n → Nat) (c : Coloring n k) :=
  ∀e f,c e=c f → (L e=L f ∨ R e=R f) → e=f

def excess (c : Coloring n k) := ∑i, ((fiber c i).card-2)

def CanMove (L R : Fin n → Nat) (c : Coloring n k) (e : Fin n) (j : Fin k) :=
  2<(fiber c (c e)).card ∧ (fiber c j).card≤1 ∧ ∀f : Fin n,c f=j → L f≠L e ∧ R f≠R e

instance (L R : Fin n → Nat) (c : Coloring n k) (e : Fin n) (j : Fin k) : Decidable (CanMove L R c e j) := by
  unfold CanMove; infer_instance

private theorem total (c : Coloring n k) : ∑i,(fiber c i).card=n := by
  have h := Finset.card_eq_sum_card_fiberwise (s:=(univ : Finset (Fin n))) (t:=(univ : Finset (Fin k))) (f:=c) (by simp)
  simpa only [fiber,card_univ,Fintype.card_fin] using h.symm

/-- The sole edge in a small colour can meet at most two edges of a
proper large colour, one per label. -/
private theorem available (L R : Fin n → Nat) (c : Coloring n k) (ok : Proper L R c) (a b : Fin k)
    (big : 2<(fiber c a).card) (small : (fiber c b).card≤1) : ∃e,c e=a ∧ CanMove L R c e b := by
  have pick : ∃e∈fiber c a,∀f∈fiber c b,L f≠L e ∧ R f≠R e := by
    by_cases nonempty : (fiber c b).Nonempty
    · obtain ⟨f,hf⟩ := nonempty
      let bad (P : Fin n → Nat) := (fiber c a).filter (fun e => P f=P e)
      have atMost (P : Fin n → Nat) (tag : P=L ∨ P=R) : (bad P).card≤1 := by
        apply card_le_one.mpr; intro e he g hg
        obtain ⟨ae,le⟩ := mem_filter.mp he
        obtain ⟨ag,lg⟩ := mem_filter.mp hg
        apply ok _ _ (((mem_filter.mp ae).2).trans (mem_filter.mp ag).2.symm)
        rcases tag with rfl|rfl
        · exact Or.inl (le.symm.trans lg)
        · exact Or.inr (le.symm.trans lg)
      have limit := (card_union_le (bad L) (bad R)).trans (Nat.add_le_add (atMost L (.inl rfl)) (atMost R (.inr rfl)))
      have notAll : ¬fiber c a⊆bad L∪bad R := fun h => (Nat.not_lt_of_ge ((card_le_card h).trans limit)) big
      obtain ⟨e,he,free⟩ := Finset.not_subset.mp notAll
      refine ⟨e,he,?_⟩
      intro g hg
      obtain rfl : g=f := card_le_one.mp small g hg f hf
      exact ⟨fun h => free (mem_union_left _ (mem_filter.mpr ⟨he,h⟩)),fun h => free (mem_union_right _ (mem_filter.mpr ⟨he,h⟩))⟩
    · obtain ⟨e,he⟩ := card_pos.mp (by omega : 0<(fiber c a).card)
      exact ⟨e,he,fun f hf => False.elim (nonempty ⟨f,hf⟩)⟩
  obtain ⟨e,he,free⟩ := pick
  have atA := (mem_filter.mp he).2
  exact ⟨e,atA,atA ▸ big,small,fun f hf => free f (mem_filter.mpr ⟨mem_univ _,hf⟩)⟩

private theorem find_move (L R : Fin n → Nat) (c : Coloring n k) (ok : Proper L R c) (cap : n≤2*k)
    (large : ∃i,2<(fiber c i).card) : ∃ej : Fin n × Fin k,CanMove L R c ej.1 ej.2 := by
  obtain ⟨a,big⟩ := large
  have spare : ∃b,(fiber c b).card≤1 := by
    by_contra! no
    have ge (i : Fin k) (_ : i∈univ) : 2≤(fiber c i).card := no i
    have more := Finset.sum_lt_sum ge (show ∃i∈univ,2<(fiber c i).card from ⟨a,mem_univ _,big⟩)
    rw [total] at more
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at more
    change k*2<n at more
    omega
  obtain ⟨b,small⟩ := spare
  obtain ⟨e,_,h⟩ := available L R c ok a b big small
  exact ⟨(e,b),h⟩

def recolor (c : Coloring n k) (e : Fin n) (b : Fin k) (f : Fin n) := if f=e then b else c f

private theorem moved (L R : Fin n → Nat) (c : Coloring n k) (ok : Proper L R c) (e : Fin n) (b : Fin k)
    (move : CanMove L R c e b) : Proper L R (recolor c e b) ∧ excess (recolor c e b)+1=excess c := by
  obtain ⟨big,small,safe⟩ := move
  have diff : c e≠b := by rintro eq; rw [eq] at big; omega
  constructor
  · intro f g color touch
    by_cases fe : f=e <;> by_cases ge : g=e
    · exact fe.trans ge.symm
    · subst f; simp [recolor,ge] at color
      exact False.elim (touch.elim (fun h => (safe g color.symm).1 h.symm) (fun h => (safe g color.symm).2 h.symm))
    · subst g; simp [recolor,fe] at color
      exact False.elim (touch.elim (safe f color).1 (safe f color).2)
    · exact ok f g (by simpa [recolor,fe,ge] using color) touch
  · let d:=recolor c e b
    have old : fiber d (c e)=(fiber c (c e)).erase e := by
      ext f; by_cases hf : f=e <;> simp [fiber,d,recolor,hf,diff,Ne.symm diff]
    have new : fiber d b=insert e (fiber c b) := by
      ext f; by_cases hf : f=e <;> simp [fiber,d,recolor,hf]
    have each (i : Fin k) : (fiber c i).card-2=((fiber d i).card-2)+(if i=c e then 1 else 0) := by
      by_cases was : i=c e
      · subst i; rw [old,card_erase_of_mem (by simp [fiber])]; simp only [ite_true,eq_self_iff_true]; omega
      by_cases now : i=b
      · subst i; rw [new,card_insert_of_not_mem (by simpa [fiber] using diff),if_neg was]; omega
      have nochange : fiber d i=fiber c i := by ext f; by_cases eq : f=e <;> simp [fiber,d,recolor,eq,Ne.symm was,Ne.symm now]
      rw [nochange,if_neg was,Nat.add_zero]
    have h := congrArg (fun F : Fin k → Nat => ∑i,F i) (funext each)
    simpa only [excess,sum_add_distrib,Finset.sum_ite_eq',mem_univ,if_true,d] using h.symm

private def candidates (n k : Nat) := (List.finRange n).flatMap (fun e => (List.finRange k).map (fun i => (e,i)))
private def seek (L R : Fin n → Nat) (c : Coloring n k) := (candidates n k).find? (fun p => decide (CanMove L R c p.1 p.2))

/-- A successful iteration moves one occurrence out of a colour of size
at least three. Stop immediately when no move is possible. -/
def rebalance (L R : Fin n → Nat) : Nat → Coloring n k → Coloring n k
  | 0,c => c
  | fuel+1,c => match seek L R c with
    | none => c
    | some (e,i) => rebalance L R fuel (recolor c e i)

theorem balanced (L R : Fin n → Nat) (fuel : Nat) (c : Coloring n k) (ok : Proper L R c) (cap : n≤2*k)
    (enough : excess c≤fuel) :
    Proper L R (rebalance L R fuel c) ∧ ∀i,(fiber (rebalance L R fuel c) i).card≤2 := by
  induction fuel generalizing c with
  | zero =>
    refine ⟨ok,?_⟩
    intro i
    have below : (fiber c i).card-2≤excess c := single_le_sum (f:=fun i => (fiber c i).card-2) (fun _ _ => Nat.zero_le _) (mem_univ i)
    change (fiber c i).card≤2
    omega
  | succ k ih =>
    cases out : seek L R c with
    | none =>
      simp only [rebalance,out]
      refine ⟨ok,?_⟩
      intro i
      by_contra! big
      obtain ⟨p,hp⟩ := find_move L R c ok cap ⟨i,big⟩
      have hit : p∈candidates n _ := List.mem_flatMap.mpr ⟨p.1,List.mem_finRange _,List.mem_map.mpr ⟨p.2,List.mem_finRange _,rfl⟩⟩
      exact List.find?_eq_none.mp out p hit (decide_eq_true hp)
    | some p =>
      obtain ⟨e,j⟩ := p
      have can : CanMove L R c e j := of_decide_eq_true (List.find?_some (p:=fun p : Fin n × Fin _ => decide (CanMove L R c p.1 p.2)) out)
      obtain ⟨proper,less⟩ := moved L R c ok e j can
      simp only [rebalance,out]
      exact ih _ proper (by omega)

/-- Compute the initial König edge-colouring, then balance its row sizes.
Parameter `k` gives `k+1` colours so the finite type is inhabited. -/
def color (k : Nat) (L R : Fin n → Nat) : Coloring n (k+1) :=
  let c:=OrdinaryExteriorPaletteColors.color k L R (List.finRange n)
  rebalance L R (excess c) c

private theorem stays_proper (L R : Fin n → Nat) (fuel : Nat) (c : Coloring n k) (ok : Proper L R c) :
    Proper L R (rebalance L R fuel c) := by
  induction fuel generalizing c with
  | zero => exact ok
  | succ fuel ih =>
    cases out : seek L R c with
    | none => simpa only [rebalance,out] using ok
    | some p =>
      obtain ⟨e,j⟩ := p
      have move := of_decide_eq_true (List.find?_some (p:=fun p : Fin n × Fin k => decide (CanMove L R c p.1 p.2)) out)
      simpa only [rebalance,out] using ih _ (moved L R c ok e j move).1

/-- Properness also holds at vertices with more than two occurrences per colour. -/
theorem always_proper (k : Nat) (L R : Fin n → Nat)
    (lg : ∀u,((List.finRange n).filter (fun e => L e==u)).length≤k+1)
    (rg : ∀u,((List.finRange n).filter (fun e => R e==u)).length≤k+1) :
    Proper L R (color k L R) := by
  apply stays_proper
  have kc := OrdinaryExteriorPaletteColors.correct L R (List.finRange n) (List.nodup_finRange _) lg rg
  intro e f eq clash
  by_contra ne
  exact kc e (List.mem_finRange _) f (List.mem_finRange _) ne clash eq

theorem correct (k : Nat) (L R : Fin n → Nat) (cap : n≤2*(k+1))
    (lg : ∀u,((List.finRange n).filter (fun e => L e==u)).length≤k+1)
    (rg : ∀u,((List.finRange n).filter (fun e => R e==u)).length≤k+1) :
    Proper L R (color k L R) ∧ ∀i,(fiber (color k L R) i).card≤2 := by
  let c:=OrdinaryExteriorPaletteColors.color k L R (List.finRange n)
  have kc := OrdinaryExteriorPaletteColors.correct L R (List.finRange n) (List.nodup_finRange _) lg rg
  have prop : Proper L R c := by
    intro e f eq clash
    by_contra ne
    exact kc e (List.mem_finRange _) f (List.mem_finRange _) ne clash eq
  exact balanced L R (excess c) c prop cap le_rfl

theorem five (L R : Fin n → Nat) (cap : n≤10)
    (lg : ∀u,((List.finRange n).filter (fun e => L e==u)).length≤5)
    (rg : ∀u,((List.finRange n).filter (fun e => R e==u)).length≤5) :
    Proper L R (color 4 L R) ∧ ∀i,(fiber (color 4 L R) i).card≤2 := correct 4 L R cap lg rg

/-- The termination budget is at most the number of physical occurrences. -/
theorem excess_le (c : Coloring n k) : excess c≤n := by
  exact (sum_le_sum (s:=(univ : Finset (Fin k))) (fun i _ => Nat.sub_le (fiber c i).card 2)).trans_eq (total c)

/-- The two degree tests and the total size bound are necessary as well
as sufficient. No restrictions on parallel edges are needed. -/
theorem five_iff (L R : Fin n → Nat) :
    (∃c : Coloring n 5,Proper L R c ∧ ∀i,(fiber c i).card≤2) ↔
    n≤10 ∧ (∀u,((List.finRange n).filter (fun e => L e==u)).length≤5) ∧
      ∀u,((List.finRange n).filter (fun e => R e==u)).length≤5 := by
  constructor
  · rintro ⟨c,ok,two⟩
    have cap := sum_le_sum (s:=(univ : Finset (Fin 5))) (fun i _ => two i)
    rw [total] at cap
    have deg (P : Fin n → Nat) (side : P=L ∨ P=R) (u : Nat) : ((List.finRange n).filter (fun e => P e==u)).length≤5 := by
      let ls := (List.finRange n).filter (fun e => P e==u)
      have nd : (ls.map c).Nodup := by
        apply ((List.nodup_finRange _).filter _).map_on
        intro e he f hf eq
        have a : P e=u := beq_iff_eq.mp (List.mem_filter.mp he).2
        have b : P f=u := beq_iff_eq.mp (List.mem_filter.mp hf).2
        exact ok e f eq (side.elim (fun h => Or.inl (h ▸ a.trans b.symm)) (fun h => Or.inr (h ▸ a.trans b.symm)))
      have bound := card_le_univ (ls.map c).toFinset
      simpa only [List.toFinset_card_of_nodup nd,List.length_map,Fintype.card_fin] using bound
    exact ⟨by simpa using cap,deg L (.inl rfl),deg R (.inr rfl)⟩
  · rintro ⟨cap,lg,rg⟩; exact ⟨color 4 L R,five L R cap lg rg⟩

end OrdinaryExteriorBalancedPairs
#print axioms OrdinaryExteriorBalancedPairs.balanced
#print axioms OrdinaryExteriorBalancedPairs.five

#print axioms OrdinaryExteriorBalancedPairs.five_iff
