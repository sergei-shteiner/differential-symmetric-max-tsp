import OrdinaryInitialPipeline
import OrdinaryEulerianSwap
import OrdinaryComponentPaths
import OrdinaryRainbowNetworkInput

/-! Ordinary and inter-block matching estimates in the transfer construction.
The external matching is obtained by optimizing on masked weights and dropping
all intra-block edges. Its score therefore pays for half the *external part
of the same optimal tour* used for the ordinary and cover estimates. -/
namespace OrdinaryTransferMatchings
open OrdinaryFactor OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryColors
  OrdinaryComponentPaths OrdinaryKiteFree TourAlgorithm PathSplice
open private uniqueRow from OrdinaryRainbowNetworkInput
variable {n : Nat}

def rows (c : First n 2) : Parts := (cyclesOf c).map (List.map Fin.val)

theorem rows_perm (c : First n 2) : (rows c).flatten.Perm (List.range n) := by
  simpa only [rows,cyclesOf_labels] using (projected_cover c).2.1

theorem rows_shape (c : First n 2) : (rows c).flatten.Nodup ∧ ∀r∈rows c,3≤r.length :=
  ⟨(rows_perm c).nodup_iff.mpr (List.nodup_range n),by simpa only [rows,cyclesOf_labels] using (projected_cover c).2.2⟩

/-- The first block containing the city; the out-of-range index `bs.length`
is a sentinel used only on cities outside the supplied cover. -/
def blockOf (bs : Parts) (v : Nat) := bs.findIdx (fun r => decide (v∈r))

theorem owner_lt (bs : Parts) (v : Nat) (hv : v∈bs.flatten) : blockOf bs v<bs.length := by
  obtain ⟨r,hr,inR⟩ := List.mem_flatten.mp hv
  exact List.findIdx_lt_length_of_exists ⟨r,hr,decide_eq_true inR⟩

theorem block_at (bs : Parts) (nd : bs.flatten.Nodup) (j : Fin bs.length) (v : Nat) (inside : v∈bs.get j) : blockOf bs v=j.val := by
  apply (List.findIdx_eq j.isLt).mpr
  refine ⟨decide_eq_true inside,?_⟩
  intro t tj
  apply decide_eq_false
  intro other
  let k : Fin bs.length := ⟨t,tj.trans j.isLt⟩
  have eq := uniqueRow bs nd (i:=k) (j:=j) (x:=v) other inside
  exact (Nat.ne_of_lt tj) (congrArg Fin.val eq)

def masked (bs : Parts) (w : Weights) (a b : Nat) := if blockOf bs a=blockOf bs b then 0 else w a b

def outside (bs : Parts) (es : List Edge) := es.filter (fun e => decide (blockOf bs e.1≠blockOf bs e.2))

theorem masked_sym (bs : Parts) (w : Weights) (sym : ∀u v,w u v=w v u) (a b : Nat) : masked bs w a b=masked bs w b a := by
  by_cases eq : blockOf bs a=blockOf bs b
  · simp [masked,eq]
  · simp [masked,eq,Ne.symm eq,sym a b]

theorem masked_nonnegative (bs : Parts) (w : Weights) (nn : ∀u v,0≤w u v) (a b : Nat) : 0≤masked bs w a b := by
  unfold masked; split <;> simp [nn]

private theorem no_internal (bs : Parts) (w : Weights) (a b : Nat) (absent : a∉bs.flatten) : internalPrices bs w a b=0 := by
  induction bs with
  | nil => rfl
  | cons r rs ih =>
    have neither : a∉r ∧ a∉rs.flatten := by simpa only [List.flatten_cons,List.mem_append,not_or] using absent
    change within r w a b+internalPrices rs w a b=0
    simp [within,neither.1,ih neither.2]

private theorem one_internal (bs : Parts) (w : Weights) (a b : Nat) (nd : bs.flatten.Nodup)
    (j : Fin bs.length) (inRow : a∈bs.get j) : internalPrices bs w a b=within (bs.get j) w a b := by
  induction bs with
  | nil => exact Fin.elim0 j
  | cons r rs ih =>
    have apart := List.pairwise_append.mp (show (r++rs.flatten).Nodup from nd)
    refine Fin.cases ?_ (fun k => ?_) j inRow
    · intro here
      change a∈r at here
      have absent : a∉rs.flatten := fun tail => apart.2.2 a here a tail rfl
      change within r w a b+internalPrices rs w a b=within r w a b
      rw [no_internal rs w a b absent,add_zero]
    · intro inside
      change a∈rs.get k at inside
      have tail : a∈rs.flatten := List.mem_flatten.mpr ⟨_,List.get_mem ..,inside⟩
      have absent : a∉r := fun here => apart.2.2 a here a tail rfl
      change within r w a b+internalPrices rs w a b=within (rs.get k) w a b
      rw [ih apart.2.1 k inside]; simp [within,absent]

/-- An edge in the optimum contributes exactly once, either to the internal
price or to the masked external price. -/
theorem split_price (bs : Parts) (w : Weights) (nd : bs.flatten.Nodup) (a b : Nat) (ha : a∈bs.flatten) (hb : b∈bs.flatten) :
    internalPrices bs w a b+masked bs w a b=w a b := by
  let ja : Fin bs.length := ⟨blockOf bs a,owner_lt bs a ha⟩
  let jb : Fin bs.length := ⟨blockOf bs b,owner_lt bs b hb⟩
  have ina : a∈bs.get ja := of_decide_eq_true (List.findIdx_getElem (p:=fun r => decide (a∈r)) (xs:=bs) (w:=owner_lt bs a ha))
  have inb : b∈bs.get jb := of_decide_eq_true (List.findIdx_getElem (p:=fun r => decide (b∈r)) (xs:=bs) (w:=owner_lt bs b hb))
  rw [one_internal bs w a b nd ja ina]
  by_cases equal : blockOf bs a=blockOf bs b
  · have eq : ja=jb := Fin.ext equal
    have atA : b∈bs.get ja := eq ▸ inb
    exact (by rw [within,if_pos (And.intro ina atA),masked,if_pos equal,add_zero])
  · have missing : b∉bs.get ja := fun here => equal (block_at bs nd ja b here).symm
    exact (by rw [within,if_neg (fun h => missing h.2),masked,if_neg equal,zero_add])

theorem split_cycle (bs : Parts) (w : Weights) (nd : bs.flatten.Nodup) (t : List Nat) (incl : ∀v∈t,v∈bs.flatten) :
    cycleCost (internalPrices bs w) t + cycleCost (masked bs w) t=cycleCost w t := by
  have splitWalk (a z : Nat) (xs : List Nat) (ha : a∈bs.flatten) (hz : z∈bs.flatten) (all : ∀v∈xs,v∈bs.flatten) :
      walk (internalPrices bs w) a xs z+walk (masked bs w) a xs z=walk w a xs z := by
    induction xs generalizing a with
    | nil => exact split_price bs w nd a z ha hz
    | cons v vs ih =>
      have hv := all v (.head _)
      have first := split_price bs w nd a v ha hv
      have rest := ih v hv (fun q hq => all q (.tail _ hq))
      simp only [walk]; omega
  cases t with
  | nil => rfl
  | cons a xs => exact splitWalk a a xs (incl a (.head _)) (incl a (.head _)) (fun v hv => incl v (.tail _ hv))

theorem outside_weight (bs : Parts) (w : Weights) (es : List Edge) : edgeWeight (masked bs w) es=edgeWeight w (outside bs es) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    by_cases same : blockOf bs e.1=blockOf bs e.2
    · simpa only [outside,List.filter_cons,decide_not,decide_eq_true same,Bool.not_true,Bool.false_eq_true,if_false,
        edgeWeight,total,masked,if_pos same,zero_add] using ih
    · change masked bs w e.1 e.2+edgeWeight (masked bs w) es=_
      simpa only [outside,List.filter_cons,decide_eq_true same,if_true,masked,if_neg same,edgeWeight,total] using congrArg (w e.1 e.2+·) ih

theorem outside_ends (bs : Parts) (es : List Edge) : (endpoints (outside bs es)).Sublist (endpoints es) := by
  induction es with
  | nil => exact .slnil
  | cons e es ih =>
    by_cases keep : blockOf bs e.1≠blockOf bs e.2
    · simp only [outside,List.filter_cons,decide_eq_true keep,if_true]
      exact (ih.cons₂ e.2).cons₂ e.1
    · simp only [outside,List.filter_cons,decide_eq_false keep,Bool.false_eq_true,if_false]
      exact (ih.cons e.2).cons e.1

/-- Every retained edge is external, endpoints are all distinct, and each
of them belongs to a row of the cover. -/
theorem outside_spec (bs : Parts) (m : First n 1) (cover : bs.flatten.Perm (List.range n)) :
    let es:=outside bs (edgeList (chosen m))
    (endpoints es).Nodup ∧ ∀e∈es,blockOf bs e.1≠blockOf bs e.2 ∧ blockOf bs e.1<bs.length ∧ blockOf bs e.2<bs.length := by
  let bag:=edgeList (chosen m)
  have pm := projected_matching m
  refine ⟨(pm.nodup_iff.mpr (List.nodup_range n)).sublist (outside_ends bs bag),?_⟩
  intro e he
  obtain ⟨inBag,cross⟩ := List.mem_filter.mp he
  have city (v : Nat) (tip : v=e.1 ∨ v=e.2) : v∈bs.flatten :=
    cover.mem_iff.mpr (pm.mem_iff.mp (List.mem_flatMap.mpr ⟨e,inBag,by simpa using tip⟩))
  exact ⟨of_decide_eq_true cross,owner_lt bs _ (city _ (.inl rfl)),owner_lt bs _ (city _ (.inr rfl))⟩

theorem matching_half (w : Weights) (sym : ∀u v,w u v=w v u) (large : 2≤n) (even : n%2=0)
    (m : First n 1) (optimal : OptimalFirst w m) (t : Tour (List.range n)) :
    cycleCost w t.val≤2*edgeWeight w (edgeList (chosen m)) :=
  (exact_max w _ t).trans (matching_bound w sym _ (by simpa using even) (by simpa using large) _ (matching_max w sym m optimal))

theorem cover_bound (w : Weights) (sym : ∀u v,w u v=w v u) (large : 3≤n)
    (c : First n 2) (optimal : OptimalFirst w c) (t : Tour (List.range n)) : cycleCost w t.val≤coverValue w (rows c) := by
  rw [OrdinaryEulerianSwap.score_cycles w sym,rows,List.flatMap_map]
  have p := total_perm (fun e : Edge => w e.1 e.2) (cyclesOf_edges c)
  exact (exact_max w _ t).trans ((OrdinaryColors.cover_bound w sym _ (by simpa using large) _ (cover_max w c optimal)).trans_eq p.symm)

/-- External matching bound for each specified tour, in particular the
optimum for the original prices. Masked optimality applies to `m`. -/
theorem external_half (bs : Parts) (cover : bs.flatten.Perm (List.range n)) (w : Weights) (sym : ∀u v,w u v=w v u)
    (large : 2≤n) (even : n%2=0) (m : First n 1) (optimal : OptimalFirst (masked bs w) m) (t : Tour (List.range n)) :
    cycleCost w t.val≤cycleCost (internalPrices bs w) t.val+2*edgeWeight w (outside bs (edgeList (chosen m))) := by
  have half := matching_half (masked bs w) (masked_sym bs w sym) large even m optimal t
  rw [outside_weight] at half
  have split := split_cycle bs w (cover.nodup_iff.mpr (List.nodup_range n)) t.val (fun _ hv => cover.mem_iff.mpr (t.property.mem_iff.mp hv))
  omega

end OrdinaryTransferMatchings
#print axioms OrdinaryTransferMatchings.block_at
#print axioms OrdinaryTransferMatchings.outside_spec
#print axioms OrdinaryTransferMatchings.matching_half
#print axioms OrdinaryTransferMatchings.cover_bound
#print axioms OrdinaryTransferMatchings.external_half
