import PrimitiveCostedTour

/-! A deterministic small-step interpreter for the fixed whole-tour program.
A transition inspects one expression, continuation, or environment cell.
The natural-number index in a variable instruction is traversed one successor
at a time; it is bounded by the fixed program text. Trees and expressions
are accessed at their outer constructor. The program never receives a clock. -/
namespace PrimitiveFirstPhysical

open PrimitiveTree (Tree Expr)
open PrimitivePointerCost (Read Executes)
open PrimitiveCostedTour (Code Halts Runs)

inductive Phase where | start | guard | advance

inductive Frame where
  | second (e : Expr)
  | join (first : Tree)
  | left
  | right
  | branch (yes no : Expr)

inductive State where
  | term (phase : Phase) (env : List Tree) (e : Expr) (stack : List Frame)
  | read (phase : Phase) (env cursor : List Tree) (index : Nat) (stack : List Frame)
  | ret (phase : Phase) (env : List Tree) (value : Tree) (stack : List Frame)
  | output (value : Tree)
  | halt (out : Tree)

def boot (p : Code) (wire : Tree) := State.term .start [wire] p.start []

/-- Exactly one interpreter transition, or no successor at a halted output. -/
def next (p : Code) : State → Option State
  | .term m env (.var i) k => some (.read m env env i k)
  | .term m env .nil k => some (.ret m env .nil k)
  | .term m env (.pair a b) k => some (.term m env a (.second b :: k))
  | .term m env (.left a) k => some (.term m env a (.left :: k))
  | .term m env (.right a) k => some (.term m env a (.right :: k))
  | .term m env (.ifNil a y z) k => some (.term m env a (.branch y z :: k))
  | .read m env [] _ k => some (.ret m env .nil k)
  | .read m env (v :: _) 0 k => some (.ret m env v k)
  | .read m env (_ :: xs) (i+1) k => some (.read m env xs i k)
  | .ret m env v k =>
    match k with
    | .second b :: rest => some (.term m env b (.join v :: rest))
    | .join u :: rest => some (.ret m env (.pair u v) rest)
    | .left :: rest => some (.ret m env v.left rest)
    | .right :: rest => some (.ret m env v.right rest)
    | .branch y z :: rest =>
      match v with
      | .nil => some (.term m env y rest)
      | .pair _ _ => some (.term m env z rest)
    | [] =>
      match m with
      | .start | .advance => some (.term .guard [v] p.guard [])
      | .guard =>
        match v with
        | .nil => some (.term .advance env p.advance [])
        | .pair _ _ => some (.output v)
  | .output v => some (.halt v.left)
  | .halt _ => none

/-- A trace counts transitions with an actual successor. -/
inductive Walk (p : Code) : State → Nat → State → Prop where
  | zero (s) : Walk p s 0 s
  | more {s u n v} : next p s = some u → Walk p u n v → Walk p s (n+1) v

private theorem one {p s u} (h : next p s = some u) : Walk p s 1 u :=
  .more h (.zero _)

private theorem cat {p s u v a b} (h : Walk p s a u) (k : Walk p u b v) :
    Walk p s (a+b) v := by
  induction h with
  | zero => simpa using k
  | more eq _ ih =>
    simpa [Nat.succ_add] using Walk.more eq (ih k)

private theorem reading (p m env k) {cursor i v a} (r : Read cursor i v a) :
    Walk p (.read m env cursor i k) a (.ret m env v k) := by
  induction r with
  | empty => exact one rfl
  | head => exact one rfl
  | tail x _ ih => exact .more rfl ih

private theorem evaluate (p m) {env e v a} (h : Executes env e v a) (k) :
    ∃ t ≤ 3*a, Walk p (.term m env e k) t (.ret m env v k) := by
  induction h generalizing k with
  | var r =>
    have pos : ∀ {xs i v l}, Read xs i v l → 0<l := by
      intro xs i v l rd
      cases rd <;> omega
    exact ⟨_,by have := pos r; omega,.more rfl (reading p m env k r)⟩
  | nil => exact ⟨1,by omega,one rfl⟩
  | pair h1 h2 ih1 ih2 =>
    obtain ⟨a,la,ta⟩ := ih1 (.second _ :: k)
    obtain ⟨b,lb,tb⟩ := ih2 (.join _ :: k)
    exact ⟨_,by omega,.more rfl (cat ta (.more rfl (cat tb (one rfl))))⟩
  | left h ih =>
    obtain ⟨t,lt,tr⟩ := ih (.left :: k)
    exact ⟨_,by omega,.more rfl (cat tr (one rfl))⟩
  | right h ih =>
    obtain ⟨t,lt,tr⟩ := ih (.right :: k)
    exact ⟨_,by omega,.more rfl (cat tr (one rfl))⟩
  | thenBranch h1 h2 ih1 ih2 =>
    obtain ⟨a,la,ta⟩ := ih1 (.branch _ _ :: k)
    obtain ⟨b,lb,tb⟩ := ih2 k
    exact ⟨_,by omega,.more rfl (cat ta (.more rfl tb))⟩
  | elseBranch h1 h2 ih1 ih2 =>
    obtain ⟨a,la,ta⟩ := ih1 (.branch _ _ :: k)
    obtain ⟨b,lb,tb⟩ := ih2 k
    exact ⟨_,by omega,.more rfl (cat ta (.more rfl tb))⟩

private theorem drive {p s out c} (h : Halts p s out c) :
    ∃ t ≤ 3*c, Walk p (.term .guard [s] p.guard []) t (.halt out) := by
  induction h with
  | stop grd =>
    obtain ⟨a,la,tr⟩ := evaluate p .guard grd []
    exact ⟨_,by omega,cat tr (.more rfl (one rfl))⟩
  | again grd adv tail ih =>
    obtain ⟨a,la,ta⟩ := evaluate p .guard grd []
    obtain ⟨b,lb,tb⟩ := evaluate p .advance adv []
    obtain ⟨d,ld,td⟩ := ih
    exact ⟨_,by omega,cat ta (.more rfl (cat tb (.more rfl td)))⟩

theorem realizes {p wire out c} (h : Runs p wire out c) :
    ∃ t ≤ 3*c+1, Walk p (boot p wire) t (.halt out) := by
  cases h with
  | start st hl =>
    obtain ⟨a,la,ta⟩ := evaluate p .start st []
    obtain ⟨b,lb,tb⟩ := drive hl
    exact ⟨_,by omega,cat ta (.more rfl tb)⟩

/-- This counter advances on a real successor and freezes at physical halt.
It observes the run and is never read by the solver. -/
def counted (p : Code) (sc : State × Nat) : State × Nat :=
  match next p sc.1 with
  | some s => (s, sc.2+1)
  | none => sc

theorem count_exact {p s u t} (w : Walk p s t u) (c : Nat) :
    (counted p)^[t] (s,c) = (u,c+t) := by
  induction w generalizing c with
  | zero => simp
  | @more s v n u eq _ ih =>
    rw [Function.iterate_succ_apply]
    have first : counted p (s,c) = (v,c+1) := by simp [counted,eq]
    rw [first,ih]
    congr 1
    omega

theorem before_halt {p s u t} (w : Walk p s t u) (c : Nat) :
    ∀ i < t, ∀ out, ((counted p)^[i] (s,c)).1 ≠ .halt out := by
  induction w generalizing c with
  | zero => simp
  | @more s v n u eq _ ih =>
    intro i hi out
    cases i with
    | zero =>
      change s ≠ .halt out
      rintro rfl
      contradiction
    | succ i =>
      rw [Function.iterate_succ_apply]
      have first : counted p (s,c)=(v,c+1) := by simp [counted,eq]
      rw [first]
      exact ih (c+1) i (by omega) out

/-- The displayed count equals the length of the executed interpreter trace.
The machine emits its output for the first time at exactly that count. -/
def First (p : Code) (wire out : Tree) (t : Nat) : Prop :=
  (counted p)^[t] (boot p wire,0) = (.halt out,t) ∧
  ∀ i < t, ∀ y, ((counted p)^[i] (boot p wire,0)).1 ≠ .halt y

theorem first_halt {p wire out k} (h : Runs p wire out k) :
    ∃ t ≤ 3*k+1, First p wire out t := by
  obtain ⟨t,lt,w⟩ := realizes h
  exact ⟨t,lt,by simpa using count_exact w 0,before_halt w 0⟩

/-- The first halting time and its output are unique. -/
theorem first_unique {p wire a b i j}
    (hi : First p wire a i) (hj : First p wire b j) : i=j ∧ a=b := by
  obtain ⟨eqi,earlyi⟩ := hi
  obtain ⟨eqj,earlyj⟩ := hj
  have n : i=j := by
    rcases lt_trichotomy i j with l | e | l
    · exact False.elim (earlyj i l a (by rw [eqi]))
    · exact e
    · exact False.elim (earlyi j l b (by rw [eqj]))
  subst j
  exact ⟨rfl,by rw [eqi] at eqj; injection eqj with h; exact State.halt.inj h⟩

open OrdinaryRationalExactWork (Input Represents)
open RationalInput (Instance score shortest longest)
open PrimitiveSource (encode)

/-- One fixed unclocked interpreter program works on every canonical
rational instance. The clock below is an observer of its small steps. -/
abbrev Statement :=
  ∃ p : Code, ∃ K d : Nat, ∀ {n : Nat} (data : Input n) (w : Instance n),
    Represents data w → (∀ i j, w i j = w j i) →
    let wire := (PrimitiveInput.packet data).wire []
    let tour := (Differential751Verified.run data).1
    tour.Perm (List.range n) ∧ score w (shortest w).val +
      (751/1000 : ℚ)*(score w (longest w).val-score w (shortest w).val) ≤ score w tour ∧
      ∃ t ≤ K*(wire.length+1)^d, First p (encode wire) (encode (PrimitiveOutput.tags (encode tour))) t

theorem of_costed (verified : PrimitiveCostedTour.Statement) : Statement := by
  obtain ⟨p,K,d,ok⟩ := verified
  refine ⟨p,3*K+1,d,?_⟩
  intro n data w valid sym
  obtain ⟨tour,quality,k,lk,run⟩ := ok data w valid sym
  obtain ⟨t,lt,first⟩ := first_halt run
  refine ⟨tour,quality,t,?_,first⟩
  let L := ((PrimitiveInput.packet data).wire []).length
  have positive : 0 < (L+1)^d := pow_pos (by omega) _
  change t ≤ (3*K+1)*(L+1)^d
  change k ≤ K*(L+1)^d at lk
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  omega

end PrimitiveFirstPhysical
#print axioms PrimitiveFirstPhysical.first_halt
#print axioms PrimitiveFirstPhysical.of_costed
