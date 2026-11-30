import cut_derandom
import cut_reciprocal

namespace CutScore
open CutDistribution CutDerandom

def ones : (gs : List Size) → Factors gs
  | [] => ()
  | _ :: gs => (fun _ => 1, ones gs)

def prodF : {gs : List Size} → Factors gs → Factors gs → Factors gs
  | [], _, _ => ()
  | _::_, x, y => (fun m => x.1 m * y.1 m, prodF x.2 y.2)

theorem ones_value (gs : List Size) (z : Sample gs) : valF (ones gs) z = 1 := by
  induction gs with
  | nil => rfl
  | cons g gs ih => change 1 * valF (ones gs) z.2 = _; simp [ih]

theorem prod_value {gs : List Size} (x y : Factors gs) (z : Sample gs) :
    valF (prodF x y) z = valF x z * valF y z := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change (x.1 z.1 * y.1 z.1) * valF (prodF x.2 y.2) z.2 =
      (x.1 z.1 * valF x.2 z.2) * (y.1 z.1 * valF y.2 z.2)
    rw [ih]; ac_rfl

def feature {gs : List Size} (p : Slot gs) : Factors gs :=
  match p with
  | .here _ tail i => ((fun m => (selected m i.val : Int)), ones tail)
  | .there _ q => (fun _ => 1, feature q)

theorem feature_value {gs : List Size} (p : Slot gs) (z : Sample gs) :
    valF (feature p) z = (readSlot p z : Int) := by
  induction p with
  | here g gs i => change _ * valF (ones gs) z.2 = _; rw [ones_value,Int.mul_one]; rfl
  | there g p ih => change 1 * valF (feature p) z.2 = _; rw [ih, Int.one_mul]; rfl

def countTerms : (gs : List Size) → List (Factors gs)
  | [] => []
  | g :: gs => ((fun m => (markCount g m : Int)), ones gs) ::
    (countTerms gs).map (fun tail => ((fun _ => 1),tail))

def vTotal {gs : List Size} (fs : List (Factors gs)) (z : Sample gs) := (fs.map (valF · z)).sum

theorem count_value (gs : List Size) (z : Sample gs) : vTotal (countTerms gs) z = (cuts gs z : Int) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have h (ts : List (Factors gs)) :
        vTotal (gs := g :: gs) (ts.map (fun tail => ((fun _ => 1), tail))) z = vTotal ts z.2 := by
      induction ts with
      | nil => rfl
      | cons t ts it =>
        change 1*valF t z.2 + vTotal _ z = valF t z.2 + vTotal ts z.2
        rw [Int.one_mul,it]
    change (markCount g z.1 : Int)*valF (ones gs) z.2 + vTotal _ z = _
    rw [ones_value, Int.mul_one, h, ih]; simp [cuts]

theorem count_length (gs : List Size) : (countTerms gs).length = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [countTerms, ih]

def keepTerms {gs : List Size} (A : Int) (es : List (Slot gs × Nat)) : List (Term gs) :=
  es.flatMap fun (p,r) => [(A*A*r, ones gs), (-(A*A*r), feature p)]

def pairTerms {gs : List Size} (A reward : Int) (p q : Slot gs) : List (Term gs) :=
  let v := prodF (feature p) (feature q)
  (reward*(4*A+8), v) :: (countTerms gs).map (fun t => (-(8*reward), prodF v t))

def edgeTerms {gs : List Size} (A : Int) (e : FarEdge gs) : List (Term gs) :=
  pairTerms A e.reward e.a e.c ++ pairTerms A e.reward e.a e.d ++
  pairTerms A e.reward e.b e.c ++ pairTerms A e.reward e.b e.d

def terms {gs : List Size} (A : Int) (es : List (Slot gs × Nat)) (fs : List (FarEdge gs)) :=
  keepTerms A es ++ fs.flatMap (edgeTerms A)

theorem term_count {gs : List Size} (A : Int) (es : List (Slot gs × Nat)) (fs : List (FarEdge gs)) :
    (terms A es fs).length = 2*es.length + (4*(gs.length+1))*fs.length := by
  have hk : (keepTerms A es).length = 2*es.length := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      change (keepTerms A es).length + 1 + 1 = _
      rw [ih]; simp [Nat.mul_add]
  have hp (e : FarEdge gs) : (edgeTerms A e).length = 4*(gs.length+1) := by
    simp [edgeTerms,pairTerms,count_length,Nat.mul_add]; omega
  have hf : (fs.flatMap (edgeTerms A)).length = (4*(gs.length+1))*fs.length := by
    induction fs with
    | nil => simp
    | cons e fs ih => simp [hp,ih,Nat.mul_add,Nat.add_comm]
  simp [terms,hk,hf]

theorem val_append {gs : List Size} (a b : List (Term gs)) (z : Sample gs) :
    valSum (a++b) z = valSum a z + valSum b z := by
  induction a with
  | nil => change _ = 0 + _; rw [Int.zero_add]; rfl
  | cons x xs ih =>
    change valT x z + valSum (xs++b) z = (valT x z+valSum xs z) + _
    rw [ih,Int.add_assoc]

theorem keep_value {gs : List Size} (A : Int) (es : List (Slot gs × Nat)) (z : Sample gs) :
    valSum (keepTerms A es) z = A*A*(retained es z : Int) := by
  induction es with
  | nil => change 0 = _*0; simp
  | cons e es ih =>
    change (A*A*e.2)*valF (ones gs) z + (-(A*A*e.2)*valF (feature e.1) z +
      valSum (keepTerms A es) z) = _
    rw [ones_value,feature_value,Int.mul_one,ih]
    have h : readSlot e.1 z = 0 ∨ readSlot e.1 z = 1 := by have := read_at_most_one e.1 z; omega
    rcases h with h | h <;>
      simp [retained, h, Int.mul_add, Int.mul_assoc] <;> omega

theorem pair_value {gs : List Size} (A r : Int) (p q : Slot gs) (z : Sample gs) :
    valSum (pairTerms A r p q) z =
      r*(readSlot p z : Int)*(readSlot q z : Int)*(4*A+8-8*(cuts gs z : Int)) := by
  let v := prodF (feature p) (feature q)
  have h (ts : List (Factors gs)) :
      valSum (ts.map (fun t => (-(8*r), prodF v t))) z = -(8*r)*valF v z * vTotal ts z := by
    induction ts with
    | nil => change 0 = _*0; simp
    | cons t ts ih =>
      change -(8*r)*valF (prodF v t) z + valSum _ z = _ * (valF t z+vTotal ts z)
      rw [prod_value,ih,Int.mul_add]; simp only [Int.mul_assoc]
  change r*(4*A+8)*valF v z + valSum _ z = _
  rw [h,count_value]
  dsimp [v]; rw [prod_value,feature_value,feature_value]
  simp only [Int.mul_sub, Int.mul_add, Int.add_mul, Int.neg_mul, Int.mul_neg,
    Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

def qprod {gs : List Size} (e : FarEdge gs) (z : Sample gs) :=
  freeEnds e.a e.b z * freeEnds e.c e.d z

def edgeScore {gs : List Size} (A : Int) (e : FarEdge gs) (z : Sample gs) : Int :=
  (e.reward : Int) * ((4*A+8)*(qprod e z : Int) - 8*((qprod e z * cuts gs z : Nat) : Int))

theorem edge_value {gs : List Size} (A : Int) (e : FarEdge gs) (z : Sample gs) :
    valSum (edgeTerms A e) z = edgeScore A e z := by
  simp only [edgeTerms,val_append,pair_value,edgeScore,qprod,freeEnds,
    Int.natCast_add,Int.natCast_mul,Int.mul_sub,Int.mul_add,Int.add_mul,
    Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  omega

private theorem edge_algebra (n X Y D : Int) (dpos : 0 ≤ D) (norm : 4*X=D)
    (moment : 16*Y ≤ (n+2)*D) :
    (n+12)*D ≤ 2*((4*(n+12)+8)*X - 8*Y) := by
  subst D
  simp only [Int.add_mul, Int.mul_add, Int.mul_sub, Int.mul_assoc,
    Int.mul_left_comm n 4] at moment ⊢
  omega

theorem edge_mean {gs : List Size} (e : FarEdge gs) :
    ((totalWidth gs : Int)+12)*(denom gs : Int)*(e.reward : Int) ≤
      2*expectI gs (edgeScore ((totalWidth gs : Int)+12) e) := by
  let A := (totalWidth gs : Int)+12
  let X := expect gs (qprod e)
  let Y := expect gs (fun z => qprod e z*cuts gs z)
  have norm := congrArg Int.ofNat (far_joint e.a e.b e.c e.d e.hac e.had e.hbc e.hbd)
  have moment := Int.ofNat_le.mpr (far_cut_moment e.a e.b e.c e.d e.hac e.had e.hbc e.hbd)
  have h := edge_algebra (totalWidth gs) X Y (denom gs) (Int.ofNat_zero_le _)
    (by simpa [X,qprod] using norm) (by simpa [Y,qprod] using moment)
  have scaled := Int.mul_le_mul_of_nonneg_right h (Int.ofNat_zero_le e.reward)
  change A * _ * _ ≤ 2 * expectI gs (fun z => (e.reward : Int) *
    ((4*A+8)*(qprod e z : Int) - 8*((qprod e z * cuts gs z : Nat) : Int)))
  rw [expectI_smul,expectI_sub,expectI_smul,expectI_smul,expectI_nat,expectI_nat]
  simpa only [A,X,Y,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] using scaled

def farScore {gs : List Size} (A : Int) (fs : List (FarEdge gs)) (z : Sample gs) : Int :=
  (fs.map (fun e => edgeScore A e z)).sum

theorem score_value {gs : List Size} (A : Int) (es : List (Slot gs × Nat))
    (fs : List (FarEdge gs)) (z : Sample gs) :
    valSum (terms A es fs) z = A*A*(retained es z : Int) + farScore A fs z := by
  rw [terms,val_append,keep_value]
  congr 1
  induction fs with
  | nil => rfl
  | cons e fs ih =>
    change valSum (edgeTerms A e ++ _) z = edgeScore A e z + _
    rw [val_append,edge_value]
    exact congrArg (edgeScore A e z + ·) ih

theorem far_mean {gs : List Size} (fs : List (FarEdge gs)) :
    ((totalWidth gs : Int)+12)*(denom gs : Int)*(farWeight fs : Int) ≤
      2*expectI gs (farScore ((totalWidth gs : Int)+12) fs) := by
  induction fs with
  | nil =>
    change _ * 0 ≤ 2*expectI gs (fun _ => 0)
    rw [expectI_const]; simp
  | cons e fs ih =>
    let A := (totalWidth gs : Int)+12
    change A * _ * ((e.reward + farWeight fs : Nat) : Int) ≤
      2*expectI gs (fun z => edgeScore A e z + farScore A fs z)
    rw [Int.natCast_add,Int.mul_add,expectI_add,Int.mul_add]
    exact Int.add_le_add (edge_mean e) ih

/-- The polynomial-size factored table yields a supported, computable
    deterministic cut attaining the same certified lower bound. -/
theorem polynomial_cut {gs : List Size} (es : List (Slot gs × Nat)) (fs : List (FarEdge gs)) :
    let A := (totalWidth gs : Int)+12
    let ts := terms A es fs
    let z := decideMasks gs ts
    supported gs z ∧
      3*A*A*(totalEdgeReward es : Int) + 2*A*(farWeight fs : Int) ≤
        4*(A*A*(retained es z : Int) + farScore A fs z) := by
  intro A ts z
  obtain ⟨ok, choice⟩ := decideMasks_spec gs ts
  refine ⟨ok, ?_⟩
  have ev := funext (score_value A es fs)
  change meanSum (terms A es fs) ≤ (denom gs : Int)*valSum (terms A es fs) z at choice
  rw [meanSum_correct,ev,expectI_add,expectI_smul,expectI_nat] at choice
  change A*A*(expect gs (retained es) : Int)+expectI gs (farScore A fs) ≤
    (denom gs : Int)*(A*A*(retained es z : Int)+farScore A fs z) at choice
  have keep := congrArg Int.ofNat (retained_reward es)
  have keep' : 4*(expect gs (retained es) : Int) = 3*((totalEdgeReward es : Int)*(denom gs : Int)) := by
    simpa using keep
  have scaled : 4*(A*A*(expect gs (retained es) : Int)) =
      (denom gs : Int)*(3*A*A*(totalEdgeReward es : Int)) := by
    calc
      _ = A*A*(4*(expect gs (retained es) : Int)) := by ac_rfl
      _ = _ := by rw [keep']; ac_rfl
  have far := far_mean fs
  change A*(denom gs : Int)*(farWeight fs : Int) ≤ 2*expectI gs (farScore A fs) at far
  apply Int.le_of_mul_le_mul_left (a := (denom gs : Int)) (h := by exact Int.ofNat_lt.mpr (positive_denom _))
  rw [Int.mul_add]
  rw [show (denom gs : Int)*(2*A*(farWeight fs : Int)) =
    2*(A*(denom gs : Int)*(farWeight fs : Int)) by ac_rfl]
  rw [show (denom gs : Int)*(4*(A*A*(retained es z : Int)+farScore A fs z)) =
    4*((denom gs : Int)*(A*A*(retained es z : Int)+farScore A fs z)) by ac_rfl]
  omega

/-- Pointwise relation of the tangent to the true reciprocal. -/
theorem tangent (A R : Int) : 2*(R-1)*(4*A+8-8*R) ≤ A*A := by
  let delta := A-4*(R-1)
  have hs : 0 ≤ delta*delta := by
    by_cases h : 0 ≤ delta
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  dsimp [delta] at hs
  simp only [Int.mul_sub,Int.sub_mul,Int.add_mul,Int.mul_add,Int.mul_assoc,
    Int.mul_left_comm A 4,Int.mul_left_comm R 4,Int.mul_left_comm R 8,
    Int.mul_comm R A,Int.mul_comm R 4, Int.mul_comm R 8, Int.one_mul,Int.mul_one] at hs ⊢
  omega

/-- A bound for the real tour follows from the factored score whenever its
    connector sum covers the quantified far endpoint products. -/
theorem tangent_sound (A R Q F T : Int) (paths : 1 < R) (qpos : 0 ≤ Q)
    (joined : Q ≤ 2*(R-1)*(T-F)) :
    A*A*F + Q*(4*A+8-8*R) ≤ A*A*T := by
  have aa : 0 ≤ A*A := by
    by_cases h : 0 ≤ A
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have b : Q*(2*(R-1)*(4*A+8-8*R)) ≤ Q*(A*A) :=
    Int.mul_le_mul_of_nonneg_left (tangent A R) qpos
  have c := Int.mul_le_mul_of_nonneg_right joined aa
  have scaled : 2*(R-1)*(Q*(4*A+8-8*R)) ≤ 2*(R-1)*(A*A*(T-F)) := by
    calc
      _ = Q*(2*(R-1)*(4*A+8-8*R)) := by ac_rfl
      _ ≤ Q*(A*A) := b
      _ ≤ (2*(R-1)*(T-F))*(A*A) := c
      _ = _ := by ac_rfl
  have est := Int.le_of_mul_le_mul_left (a := 2*(R-1)) scaled (by omega)
  rw [Int.mul_sub (A*A) T F] at est; omega

end CutScore
