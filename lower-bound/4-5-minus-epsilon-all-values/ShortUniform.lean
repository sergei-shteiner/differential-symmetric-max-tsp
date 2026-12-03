import ShortDraw
import LayerAverage

namespace CappedShortUniform
open CappedShortLaw CappedShortDraw LayerAverage Finset TourAlgorithm
open scoped BigOperators

/-- Independence of one boundary indicator from any observable insensitive
to that label. Both the first and the last of the L labels are counted. -/
private theorem boundary_factor {n L : ℕ} (hL : 2 ≤ L) (i : Fin n)
    (g : Layers n L → ℚ) (other : ∀ x t, g (setAt x i t) = g x) :
    (L:ℚ) * avg (fun x => (boundary L (x i).val : ℚ) * g x) = 2*avg g := by
  let a : Fin L := ⟨0,by omega⟩
  let b : Fin L := ⟨L-1,by omega⟩
  have ne : a ≠ b := by intro eq; have h := congrArg Fin.val eq; dsimp [a,b] at h; omega
  have convert (x : Layers n L) :
      (boundary L (x i).val : ℚ) * g x =
      (if x i=a then g x else 0) + (if x i=b then g x else 0) := by
    have low : (x i).val = 0 ↔ x i = a := @Fin.val_inj L (x i) a
    have high : (x i).val+1 = L ↔ x i = b := by
      change _ ↔ x i = ⟨L-1,_⟩
      rw [← Fin.val_inj]; simp; omega
    unfold boundary
    simp only [low,high]
    by_cases left : x i=a
    · have right : x i≠b := fun e => ne (left.symm.trans e)
      simp [left,right,ne]
    · by_cases right : x i=b
      · simp [right,Ne.symm ne]
      · simp only [left,right,or_self,if_false,Nat.cast_zero,zero_mul,zero_add]
  have A := pin i a g
  have B := pin i b g
  simp only [Fintype.card_fin,other] at A B
  simp only [convert,avg_add,mul_add,A,B,two_mul]

/-- Joint finite expectation for uniform labels followed by a conditional
lottery over all partial matchings encoded as permutations. -/
private theorem joint {n L : ℕ} (p : Layers n L → Choice n → ℚ)
    (g : Layers n L × Choice n → ℚ) :
    (∑ z, (p z.1 z.2 / Fintype.card (Layers n L))*g z) =
    avg (fun x => ∑ σ, p x σ * g (x,σ)) := by
  classical
  simp only [avg,Fintype.sum_prod_type,div_mul_eq_mul_div,Finset.sum_div]

set_option maxHeartbeats 1000000 in
/-- Construct the joint law from marginal matrices for each labelling.
The only remaining estimates concern scalar expected row and column loads.
The theorem supplies the matching support, pairwise boundary calculation,
normalization, endpoint moments, path assembly and a Hamiltonian tour. -/
theorem short_of_incidence {n L : ℕ} (hL : 2 ≤ L) (large : 2*L ≤ n) (s : Weights)
    (sym : ∀ i < n, ∀ j < n, s i j = s j i)
    (y : Layers n L → Fin n → Fin n → ℚ)
    (p : Layers n L → Choice n → ℚ)
    (nn : ∀ x σ, 0 ≤ p x σ) (normalized : ∀ x, ∑ σ, p x σ = 1)
    (marginal : ∀ x i j, (∑ σ, if LayerMatching.selected σ i j then p x σ else 0) = y x i j)
    (legal : ∀ x (i j : Fin n), 0 < y x i j → (x i).val+1=(x j).val ∧ clip s i j = 0)
    (outgoing : ∀ i, ((L:ℚ)-1)/(L:ℚ) - 1/(L:ℚ)^2 ≤ avg (fun x => ∑ j, y x i j))
    (incoming : ∀ j, ((L:ℚ)-1)/(L:ℚ) - 1/(L:ℚ)^2 ≤ avg (fun x => ∑ i, y x i j)) :
    ∃ t : Tour (List.range n), (L:ℤ)*PathSplice.cycleCost s t.val ≤
      6*PathSplice.cycleCost (clip s) (exact (clip s) (List.range n)).val := by
  classical
  letI : Nonempty (Fin L) := ⟨⟨0,by omega⟩⟩
  let d (z : Layers n L × Choice n) := draw (clip s) z.1 (p z.1) (y z.1) (nn z.1)
    (marginal z.1) (legal z.1) z.2
  let m (z : Layers n L × Choice n) := p z.1 z.2 / (Fintype.card (Layers n L):ℚ)
  have cond (f : Layers n L → ℚ) (x : Layers n L) :
      (∑ σ, p x σ * f x) = f x := by rw [← Finset.sum_mul,normalized,one_mul]
  have mm : ∑ z, m z = 1 := by
    have k := joint p (fun _ => 1)
    simpa [m,normalized] using k
  have positive : (0:ℚ) < L := by exact_mod_cast (show 0<L by omega)
  let B (i : Fin n) (x : Layers n L) : ℚ := boundary L (x i).val
  have b1 (i : Fin n) : (L:ℚ) * avg (B i) = 2 := by
    simpa [B] using boundary_factor hL i (fun _ => 1) (fun _ _ => rfl)
  have b2 (i j : Fin n) (ne : i ≠ j) :
      (L:ℚ)^2 * avg (fun x => B i x * B j x) = 4 := by
    have h := boundary_factor hL i (B j) (fun x t => by simp [setAt,B,Ne.symm ne])
    change (L:ℚ) * avg (fun x => B i x * B j x) = _ at h
    rw [sq,mul_assoc,h,mul_left_comm,b1]; norm_num
  apply CappedShortSigned.signed_short_tour s sym d m
    (fun z => div_nonneg (nn _ _) (by positivity)) mm (by omega) large
  · intro i hi j hj ne
    let u : Fin n := ⟨i,hi⟩
    let v : Fin n := ⟨j,hj⟩
    have un : u ≠ v := fun eq => ne (congrArg Fin.val eq)
    have k := joint p (fun z => B u z.1 * B v z.1)
    have eq (z : Layers n L × Choice n) (i : Fin n) :
        (d z).layer i.val = (z.1 i).val := layer_draw ..
    change (L:ℚ)^2 * (∑ z, m z * ((boundary L ((d z).layer u.val) *
      boundary L ((d z).layer v.val) : ℕ):ℚ)) ≤ 4
    simp only [fun z => eq z u,fun z => eq z v,Nat.cast_mul]
    change (L:ℚ)^2 * (∑ z, m z * (B u z.1 * B v z.1)) ≤ 4
    rw [show (∑ z, m z * (B u z.1 * B v z.1)) = avg (fun x => B u x * B v x) by simpa only [m,cond (fun x => B u x * B v x)] using k,b2 u v un]
  · intro i hi
    let u : Fin n := ⟨i,hi⟩
    let M (x : Layers n L) := ∑ σ, p x σ * (missing (d (x,σ)) i : ℚ)
    let O (x : Layers n L) := ∑ j, y x u j
    let I (x : Layers n L) := ∑ j, y x j u
    have account (x : Layers n L) : M x + B u x + O x + I x = 2 := by
      have per (σ : Choice n) :
          (missing (d (x,σ)) i : ℚ) + B u x +
            (((d (x,σ)).arcs.map Prod.fst).count i : ℚ) + (((d (x,σ)).arcs.map Prod.snd).count i : ℚ) = 2 := by
        have h := incidence_account (d (x,σ)) u.val
        rw [show (d (x,σ)).layer u.val = (x u).val from layer_draw ..] at h
        dsimp only [B]
        exact_mod_cast h
      have sum := congrArg (fun f : Choice n → ℚ => ∑ σ, p x σ * f σ) (funext per)
      simp only [mul_add,Finset.sum_add_distrib] at sum
      change M x + (∑ σ, p x σ * B u x) + _ + _ = ∑ σ, p x σ * 2 at sum
      rw [cond,source_mass (clip s) x (p x) (y x) (nn x) (marginal x) (legal x) u,
          target_mass (clip s) x (p x) (y x) (nn x) (marginal x) (legal x) u,
          ← Finset.sum_mul,normalized,one_mul] at sum
      exact sum
    have mean := congr_avg account
    simp only [avg_add,avg_const] at mean
    have go := outgoing u
    have gi := incoming u
    change ((L:ℚ)-1)/(L:ℚ)-1/(L:ℚ)^2 ≤ avg O at go
    change ((L:ℚ)-1)/(L:ℚ)-1/(L:ℚ)^2 ≤ avg I at gi
    have bb := b1 u
    have scale : (((L:ℚ)-1)/(L:ℚ)-1/(L:ℚ)^2)*(L:ℚ)^2 = ((L:ℚ)-1)*L-1 := by
      field_simp [ne_of_gt positive]; ring
    have og := mul_le_mul_of_nonneg_right go (sq_nonneg (L:ℚ))
    have ig := mul_le_mul_of_nonneg_right gi (sq_nonneg (L:ℚ))
    rw [scale] at og ig
    have bound : (L:ℚ)^2 * avg M ≤ 2 := by
      nlinarith only [og,ig,congrArg (fun q : ℚ => q * L^2) mean,
        congrArg (fun q : ℚ => q * L) bb]
    have k := joint p (fun z => (missing (d z) i : ℚ))
    change (L:ℚ)^2 * (∑ z, m z * (missing (d z) i : ℚ)) ≤ 2
    exact (by rw [show (∑ z, m z * (missing (d z) i : ℚ)) = avg M from k]; exact bound)

end CappedShortUniform
#print axioms CappedShortUniform.short_of_incidence
