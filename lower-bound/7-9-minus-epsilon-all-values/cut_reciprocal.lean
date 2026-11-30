import cut_distribution
import approx_patching

namespace CutDistribution

private theorem list_weight_mono (xs : List Nat) (w f h : Nat → Nat)
    (mono : ∀ i ∈ xs, 0 < w i → f i ≤ h i) : weightSum xs w f ≤ weightSum xs w h := by
  induction xs with
  | nil => simp [weightSum]
  | cons i rest ih =>
    have tail := ih (fun j hj hw => mono j (by simp [hj]) hw)
    have head : w i * f i ≤ w i * h i := by
      by_cases ok : 0 < w i
      · exact Nat.mul_le_mul_left _ (mono i (by simp) ok)
      · have hz : w i = 0 := by omega
        simp [hz]
    change w i * f i + weightSum rest w f ≤ w i * h i + weightSum rest w h
    omega

theorem expect_mono (gs : List Size) (f h : Sample gs → Nat)
    (mono : ∀ z, supported gs z → f z ≤ h z) : expect gs f ≤ expect gs h := by
  induction gs with
  | nil => exact mono () True.intro
  | cons g gs ih =>
    apply list_weight_mono
    intro m hm hw
    apply ih
    intro z hz
    exact mono (m,z) ⟨List.mem_range.mp hm, hw, hz⟩

theorem total_cuts_upper (gs : List Size) (z : Sample gs) (ok : supported gs z) :
    cuts gs z ≤ totalWidth gs := by
  induction gs with
  | nil => simp [cuts, totalWidth]
  | cons g gs ih =>
    obtain ⟨hm, positive, rest⟩ := ok
    have pow7 : ∀ (g : Size), 2 ^ width g ≤ 128 := by decide
    have h : markCount g z.1 ≤ 2 :=
      (supported_cuts g ⟨z.1, Nat.lt_of_lt_of_le hm (pow7 g)⟩ positive).2
    have t := ih z.2 rest
    change markCount g z.1 + cuts gs z.2 ≤ (4 + g.val) + totalWidth gs
    omega

/-- Positive and divisible by all integers in [1,n]. -/
def common : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * common n

theorem common_pos (n : Nat) : 0 < common n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (by omega) ih

theorem divides_common (n d : Nat) (pos : 0 < d) (le : d ≤ n) : d ∣ common n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases eq : d = n+1
    · subst d
      exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left _ _)

private theorem nat_tangent (a x y K : Nat) (mul : x*y=K) :
    a*K + a*K ≤ K*x + (a*a)*y := by
  apply Int.ofNat_le.mp
  have hh := ApproxPatching.reciprocal_tangent (Int.ofNat a) (Int.ofNat x) (Int.ofNat y)
    (Int.ofNat K) (Int.ofNat_nonneg _) (by
      change (x : Int) * (y : Int) = (K : Int)
      rw [←Int.ofNat_mul, mul])
  simpa only [Int.ofNat_add, Int.ofNat_mul] using hh

def cutDen (gs : List Size) (z : Sample gs) := 4 * (cuts gs z - 1)
def unitDen (gs : List Size) := common (4 * totalWidth gs)
def invCut (gs : List Size) (z : Sample gs) := unitDen gs / cutDen gs z

theorem reciprocal_exact (gs : List Size) (hn : 21 ≤ totalWidth gs) (z : Sample gs)
    (ok : supported gs z) : cutDen gs z * invCut gs z = unitDen gs := by
  have hlo := total_cuts_lower gs z ok
  have hhi := total_cuts_upper gs z ok
  have positive : 0 < cutDen gs z := by unfold cutDen; omega
  have bounded : cutDen gs z ≤ 4 * totalWidth gs := by unfold cutDen; omega
  exact Nat.mul_comm _ _ ▸ Nat.div_mul_cancel (divides_common _ _ positive bounded)

theorem reciprocal_on_product (gs : List Size) (hn : 21 ≤ totalWidth gs) (W : Sample gs → Nat)
    (a : Nat) (ha : 0 < a)
    (first : expect gs (fun z => W z * cutDen gs z) ≤ a * expect gs W) :
    unitDen gs * expect gs W ≤ a * expect gs (fun z => W z * invCut gs z) := by
  let K := unitDen gs
  have tangent (z : Sample gs) (ok : supported gs z) :
       (a*K) * W z + (a*K) * W z ≤ K * (W z * cutDen gs z) +
          (a*a) * (W z * invCut gs z) := by
    have h := Nat.mul_le_mul_right (W z)
      (nat_tangent a _ _ K (reciprocal_exact gs hn z ok))
    rw [Nat.add_mul, Nat.add_mul] at h
    simpa only [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using h
  have integrated := expect_mono gs _ _ tangent
  simp only [expect_add, expect_scale_left] at integrated
  have hu := Nat.mul_le_mul_left K first
  apply Nat.le_of_mul_le_mul_left (c := a)
  · change a * (K * expect gs W) ≤ _
    simp only [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] at integrated hu ⊢
    omega
  · exact ha

/-- The genuine independent mark sampler and exact scaled reciprocal are
    combined. The actual connector probability for a far pair is
    2 * expect(W * invCut) / (unitDen * denom), so this proves the declared
    lower bound 1/[2(n+12)]. No conditional distribution is supplied. -/
theorem far_connector (gs : List Size) (hn : 21 ≤ totalWidth gs) (a b c d : Slot gs)
    (hac : indexOf a ≠ indexOf c) (had : indexOf a ≠ indexOf d)
    (hbc : indexOf b ≠ indexOf c) (hbd : indexOf b ≠ indexOf d) :
    unitDen gs * denom gs ≤ 4 * (totalWidth gs + 12) *
      expect gs (fun z => (freeEnds a b z * freeEnds c d z) * invCut gs z) := by
  let W := fun z => freeEnds a b z * freeEnds c d z
  have normalization : 4 * expect gs W = denom gs := far_joint a b c d hac had hbc hbd
  have moment : 16 * expect gs (fun z => W z * cuts gs z) ≤
      (totalWidth gs + 2) * denom gs := far_cut_moment a b c d hac had hbc hbd
  have bound := expect_mono gs (fun z => W z * cutDen gs z)
        (fun z => (W z * cuts gs z) * 4) (by
          intro z _
          have h := Nat.mul_le_mul_left (W z)
            (Nat.mul_le_mul_left 4 (Nat.sub_le (cuts gs z) 1))
          simpa only [cutDen, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h)
  rw [expect_scale] at bound
  rw [←normalization] at moment
  have first : expect gs (fun z => W z * cutDen gs z) ≤ (totalWidth gs + 12) * expect gs W := by
    rw [Nat.add_mul, Nat.mul_left_comm (totalWidth gs) 4] at moment
    rw [Nat.add_mul]
    omega
  have last := Nat.mul_le_mul_left 4 (reciprocal_on_product gs hn W (totalWidth gs + 12) (by omega) first)
  rw [←normalization]
  simpa only [W, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using last

structure FarEdge (gs : List Size) where
  a : Slot gs
  b : Slot gs
  c : Slot gs
  d : Slot gs
  hac : indexOf a ≠ indexOf c
  had : indexOf a ≠ indexOf d
  hbc : indexOf b ≠ indexOf c
  hbd : indexOf b ≠ indexOf d
  reward : Nat

def farWeight {gs : List Size} (xs : List (FarEdge gs)) := (xs.map FarEdge.reward).sum
def farUnits {gs : List Size} (xs : List (FarEdge gs)) (z : Sample gs) :=
  (xs.map (fun e => e.reward * ((freeEnds e.a e.b z * freeEnds e.c e.d z) * invCut gs z))).sum

theorem far_reward_sum (gs : List Size) (hn : 21 ≤ totalWidth gs) (xs : List (FarEdge gs)) :
    (unitDen gs * denom gs) * farWeight xs ≤
      (4 * (totalWidth gs + 12)) * expect gs (farUnits xs) := by
  induction xs with
  | nil => simp [farWeight, farUnits, expect_const]
  | cons x xs ih =>
    have h := Nat.mul_le_mul_right x.reward (far_connector gs hn x.a x.b x.c x.d x.hac x.had x.hbc x.hbd)
    have e : farUnits (x :: xs) = (fun z =>
        x.reward * ((freeEnds x.a x.b z * freeEnds x.c x.d z) * invCut gs z) + farUnits xs z) := rfl
    rw [e, expect_add, expect_scale_left, Nat.mul_add]
    change (unitDen gs * denom gs) * (x.reward + farWeight xs) ≤ _
    rw [Nat.mul_add]
    have h' : unitDen gs * denom gs * x.reward ≤ 4 * (totalWidth gs + 12) *
        (expect gs (fun z => (freeEnds x.a x.b z * freeEnds x.c x.d z) * invCut gs z) * x.reward) := by
      simpa only [Nat.mul_assoc] using h
    exact Nat.add_le_add h' ih

/-- Conditional expected retained reward plus far connectors, scaled by K.
    Other connectors have nonnegative rewards and can be dropped. -/
def scoreUnits {gs : List Size} (cover : List (Slot gs × Nat)) (far : List (FarEdge gs))
    (z : Sample gs) := unitDen gs * retained cover z + 2 * farUnits far z

theorem expected_score (gs : List Size) (hn : 21 ≤ totalWidth gs)
    (cover : List (Slot gs × Nat)) (far : List (FarEdge gs)) :
    (unitDen gs * denom gs) * (3 * (totalWidth gs + 12) * totalEdgeReward cover + 2 * farWeight far)
      ≤ (4 * (totalWidth gs + 12)) * expect gs (scoreUnits cover far) := by
  have keep := congrArg (fun x => (totalWidth gs + 12) * unitDen gs * x) (retained_reward cover)
  have connect := Nat.mul_le_mul_left 2 (far_reward_sum gs hn far)
  let v := totalWidth gs + 12
  have ke : (unitDen gs * denom gs) * (3*v*totalEdgeReward cover) =
      (4*v) * (expect gs (retained cover) * unitDen gs) := by
    simpa only [v, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using keep.symm
  have co : (unitDen gs * denom gs) * (2 * farWeight far) ≤
      (4*v) * (expect gs (farUnits far) * 2) := by
    simpa only [v, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using connect
  change (unitDen gs * denom gs) * (3*v*totalEdgeReward cover + 2*farWeight far) ≤
    (4*v) * expect gs (fun z => unitDen gs * retained cover z + 2 * farUnits far z)
  rw [expect_add, expect_scale_left, expect_scale_left, Nat.mul_add (unitDen gs * denom gs),
    Nat.mul_add (4*v), ke]
  exact Nat.add_le_add_left co _

theorem positive_denom (gs : List Size) : 0 < denom gs := Nat.pow_pos (by decide)

/-- There is a positive-probability cut state achieving at least the full
    product expectation. This also applies to every remaining finite prefix
    in the deterministic conditional-expectation algorithm. -/
theorem supported_witness (gs : List Size) (f : Sample gs → Nat) :
    ∃ z, supported gs z ∧ expect gs f ≤ denom gs * f z := by
  apply Classical.byContradiction
  intro no
  have h (z : Sample gs) (hs : supported gs z) : denom gs * f z + 1 ≤ expect gs f := by
    have hn : ¬expect gs f ≤ denom gs * f z := fun hle => no ⟨z, hs, hle⟩
    omega
  have weighted := expect_mono gs (fun z => denom gs * f z + 1) (fun _ => expect gs f) h
  rw [expect_add, expect_scale_left, expect_const, expect_const, Nat.mul_comm (expect gs f)] at weighted
  have pd := positive_denom gs
  omega

theorem cut_witness (gs : List Size) (hn : 21 ≤ totalWidth gs)
    (cover : List (Slot gs × Nat)) (far : List (FarEdge gs)) :
    ∃ z, supported gs z ∧
      unitDen gs * (3 * (totalWidth gs + 12) * totalEdgeReward cover + 2 * farWeight far) ≤
      (4 * (totalWidth gs + 12)) * scoreUnits cover far z := by
  obtain ⟨z, support, value⟩ := supported_witness gs (scoreUnits cover far)
  refine ⟨z, support, ?_⟩
  have h := Nat.le_trans (expected_score gs hn cover far)
    (Nat.mul_le_mul_left (4 * (totalWidth gs + 12)) value)
  apply Nat.le_of_mul_le_mul_left (c := denom gs) _ (positive_denom gs)
  simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h

end CutDistribution
