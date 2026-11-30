import cross_graph
open CrossParityCertificate
namespace CrossPinKernel

/-! Each word gets one base-2^25 digit. Each hub column is a 0/1 truth
table in those digits. The elaborator supplies only the candidate pins.
The kernel constructs the odd columns directly from the graph. -/
def radix : Nat := 2^25
def numWords : Nat := 32768
def slots : Nat := (radix^numWords - 1)/(radix-1)
/-- Alternating blocks of 2^(j−1) zero and one digits, in ordinary word order. -/
def bitColumn (j : Nat) : Nat :=
  let s := radix^(2^(j-1))
  ((s-1)/(radix-1)) * s * ((radix^numWords-1)/(s*s-1))

open Lean Elab Term in
elab "pinColumns%" : term => do
  let ctx ← readThe Lean.Core.Context
  let dir := (System.FilePath.mk ctx.fileName).parent.getD "."
  let mut witness : Std.HashMap Nat Nat := {}
  for row in (← IO.FS.readFile (dir / "pin_witnesses.txt")).splitOn "\n" do
    if row.isEmpty then continue
    let [mask,p] := (← (row.splitOn " ").mapM fun s => match s.toNat? with | some n => pure n | none => throwError "invalid row") | throwError "bad row"
    witness := witness.insert mask p
  let mut changes : Array Nat := Array.mkArray 15 0
  for row in (← IO.FS.readFile (dir / "parity_edges.txt")).splitOn "\n" do
    if row.isEmpty then continue
    let [u,v,c] := (← (row.splitOn " ").mapM fun s => match s.toNat? with | some n => pure n | none => throwError "invalid row") | throwError "bad edge"
    changes := changes.set! (c-1) (changes[c-1]! ^^^ ((1 <<< u) ||| (1 <<< (336+v))))
  let mut masks := #[0]
  for col in changes do
    masks := masks ++ masks.map (· ^^^ col)
  -- Build independent 64-word pieces. Combine pieces by a balanced tree.
  let mut groups : Array (Array Nat) := #[]
  for g in [:512] do
    let mut group := Array.mkArray 672 0
    for i in [:64] do
      let some p := witness.get? masks[g*64+i]! | throwError "missing pins"
      for v in [:672] do
        if p.testBit v then group := group.set! v (group[v]! ||| (1 <<< (25*i)))
    groups := groups.push group
  let mut bits := 25*64
  for _ in [:9] do
    let mut next := #[]
    for i in [:groups.size/2] do
      let lo := groups[2*i]!
      let hi := groups[2*i+1]!
      next := next.push (lo.zipWith hi (fun a b => a ||| (b <<< bits)))
    groups := next
    bits := 2*bits
  return toExpr groups[0]!.toList

def pins : List Nat := pinColumns%
def odds : List Nat := hubRows.map (fun row => row.foldl (fun value j => value ^^^ bitColumn j) 0)
def isIndep : Bool := edges.all (fun (u,v,_) => (pins[u]! &&& pins[partSize+v]!) == 0)

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem compatible : pins.length = 672 ∧ odds.length = 672 ∧
    (pins.zip odds).all (fun (p,o) => p &&& o == p && o &&& slots == o) = true := by decide!
theorem independent : isIndep = true := by decide!
def pinMass : Nat := pins.sum % (radix-1)
def oddMass : Nat := odds.sum % (radix-1)

theorem pin_moment : pinMass = 7031840 := by decide!
theorem odd_moment : oddMass = 11010048 := by decide!
theorem lane_bound : 672*numWords < radix-1 := by decide
/-- The flag at bit ten turns on precisely for counts at least 337. -/
theorem per_word_cap : ((687*slots + pins.sum) &&& (1024*slots)) = 0 := by decide!

def encodeDigits (base : Nat) (digits : List Nat) : Nat :=
  digits.foldr (fun x rest => x + base*rest) 0

/-- If the true digit sum fits below base−1, reducing the packed number
modulo base−1 recovers that sum without a wraparound. -/
theorem digit_mass_mod (base : Nat) (h : 2 < base) (digits : List Nat) :
    encodeDigits base digits % (base-1) = digits.sum % (base-1) := by
  induction digits with
  | nil => rfl
  | cons x xs ih =>
    change (x + base * encodeDigits base xs) % (base-1) = (x + xs.sum) % (base-1)
    have baseMod : base % (base-1) = 1 := by
      have e : base = 1 + (base-1) := by omega
      calc
        base % (base-1) = (1 + (base-1)) % (base-1) := congrArg (· % (base-1)) e
        _ = 1 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [Nat.add_mod, Nat.mul_mod, baseMod, Nat.one_mul, ih]
    simp [Nat.add_mod]

theorem digit_mass_exact (base : Nat) (h : 2 < base) (digits : List Nat)
    (bound : digits.sum < base-1) : encodeDigits base digits % (base-1) = digits.sum := by
  rw [digit_mass_mod base h digits, Nat.mod_eq_of_lt bound]

#print axioms compatible
#print axioms pin_moment
end CrossPinKernel
