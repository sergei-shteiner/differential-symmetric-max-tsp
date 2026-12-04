import PrimitiveInputLayout
import OperationalTrace

/-! A four-symbol tape loader. One bit of a city key doubles the existing
unary value by traversing its old spine, allocating one successor on a
shared suffix per iteration. A fixed expression in the primitive pointer
language implements the entire transition, including initialization of a
doubling loop. No multiplication or unbounded comparison is an instruction. -/
namespace PrimitiveInput
open PrimitiveTree (Tree Expr)
open OperationalTrace (Within)
open OrdinaryRationalExactWork (Input Represents payload)
open RationalBitPreparation (Fraction Word value inputVolume)
open private value_bits from RationalBitPreparation

inductive Token where
  | empty | join | bit (b : Bool)

def token : Token → Tree
  | .empty => .nil
  | .join => .pair .nil .nil
  | .bit b => .pair (.pair .nil .nil) (flag b)

def reading (wire stack : Tree) : Tree := .pair .nil (.pair wire stack)
def growing (remaining acc digit wire stack : Tree) : Tree :=
  .pair (.pair .nil .nil) (.pair remaining (.pair acc (.pair digit (.pair wire stack))))

private def readE (wire stack : Expr) : Expr := .pair .nil (.pair wire stack)
private def growE (pending acc digit wire stack : Expr) : Expr :=
  .pair (.pair .nil .nil) (.pair pending (.pair acc (.pair digit (.pair wire stack))))

/-- One fixed expression made exclusively of field reads, constructor
allocation, nil tests and fixed input-variable access. -/
def loader : Expr :=
  let s := Expr.var 0
  let f := s.right
  let wire := f.left
  let stk := f.right
  let op := wire.left
  let rest := wire.right
  let rem := f.left
  let acc := f.right.left
  let digit := f.right.right.left
  let back := f.right.right.right
  .ifNil s.left
    (.ifNil wire s
      (.ifNil op (readE rest (.pair .nil stk))
        (.ifNil op.left
          (readE rest (.pair (.pair stk.right.left stk.left) stk.right.right))
          (growE stk.left stk.left op.right rest stk.right))))
    (.ifNil rem
      (readE back.left (.pair (.ifNil digit acc (.pair .nil acc)) back.right))
      (growE rem.right (.pair .nil acc) digit back.left back.right))

def tick (s : Tree) : Tree := loader.eval [s]

private def read (wire : List Token) (stack : Tree) := reading (chain token wire) stack
private def grow (n k : Nat) (digit : Bool) (wire : List Token) (stack : Tree) :=
  growing (unary n) (unary k) (flag digit) (chain token wire) stack

private theorem grow_run (n k : Nat) (digit : Bool) (wire : List Token) (stack : Tree) :
    Within tick (grow n k digit wire stack)
      (read wire (.pair (unary (k+n+digit.toNat)) stack)) (n+1) := by
  induction n generalizing k with
  | zero =>
    apply Within.one
    cases digit <;> rfl
  | succ n ih =>
    have one : tick (grow (n+1) k digit wire stack) = grow n (k+1) digit wire stack := rfl
    have r := (Within.one one).seq (ih (k+1))
    simpa only [Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using r

private def digits : List Bool → List Token → List Token
  | [], w => w
  | b::bs,w => digits bs (.bit b::w)

private def digitCost : List Bool → Nat
  | [] => 0
  | _::bs => digitCost bs + value bs + 2

private theorem digits_run (bits : List Bool) (wire : List Token) (stack : Tree) :
    Within tick (read (digits bits wire) (.pair .nil stack))
      (read wire (.pair (unary (value bits)) stack)) (digitCost bits) := by
  induction bits generalizing wire with
  | nil => exact Within.refl _
  | cons b bs ih =>
    have r := ih (.bit b::wire)
    have one : tick (read (.bit b::wire) (.pair (unary (value bs)) stack)) =
        grow (value bs) (value bs) b wire stack := rfl
    have all := (r.seq (Within.one one)).seq (grow_run (value bs) (value bs) b wire stack)
    convert all using 2 <;> simp [digits,digitCost,value,two_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> omega

private theorem digits_length (bs : Word) (xs : List Token) :
    (digits bs xs).length = bs.length+xs.length := by
  induction bs generalizing xs with
  | nil => simp [digits]
  | cons b bs ih =>
    rw [digits,ih]
    simp [Nat.add_comm,Nat.add_left_comm]

private theorem digits_read_cost (bs : Word) : bs.length ≤ digitCost bs := by
  induction bs with
  | nil => decide
  | cons b bs ih => simp only [List.length_cons,digitCost]; omega

private theorem digitCost_le (bits : List Bool) : digitCost bits ≤ value bits + 2*bits.length := by
  induction bits with
  | nil => simp [digitCost,value]
  | cons b bs ih => simp only [digitCost,value,List.length_cons]; omega

/-- Abstract syntax for a wire fragment. An index is serialized with its
binary digits; it is the only constructor that grows into a larger tree. -/
inductive Fragment where
  | nil | pair (l r : Fragment) | key (n : Nat)

def Fragment.tree : Fragment → Tree
  | .nil => .nil
  | .pair l r => .pair l.tree r.tree
  | .key n => unary n

def Fragment.wire : Fragment → List Token → List Token
  | .nil,w => .empty::w
  | .pair l r,w => l.wire (r.wire (.join::w))
  | .key n,w => .empty::digits n.bits w

def Fragment.work : Fragment → Nat
  | .nil => 1
  | .pair l r => l.work + r.work + 1
  | .key n => 1 + digitCost n.bits

theorem wire_length (p : Fragment) (tail : List Token) :
    (p.wire tail).length ≤ p.work + tail.length := by
  induction p generalizing tail with
  | nil => simp [Fragment.wire,Fragment.work,Nat.add_comm]
  | pair a b ha hb =>
    have i := ha (b.wire (.join::tail))
    have j := hb (.join::tail)
    simp only [List.length_cons] at j
    simp only [Fragment.wire,Fragment.work]
    omega
  | key n =>
    have := digits_read_cost n.bits
    simp only [Fragment.wire,Fragment.work,List.length_cons,digits_length]
    omega

theorem fragment_run (p : Fragment) (wire : List Token) (stack : Tree) :
    Within tick (read (p.wire wire) stack) (read wire (.pair p.tree stack)) p.work := by
  induction p generalizing wire stack with
  | nil => exact Within.one rfl
  | pair l r il ir =>
    have a := il (r.wire (.join::wire)) stack
    have b := ir (.join::wire) (.pair l.tree stack)
    have c : tick (read (.join::wire) (.pair r.tree (.pair l.tree stack))) =
        read wire (.pair (.pair l.tree r.tree) stack) := rfl
    exact (a.seq b).seq (Within.one c)
  | key n =>
    have start : tick (read (Fragment.wire (.key n) wire) stack) =
      read (digits n.bits wire) (.pair .nil stack) := rfl
    simpa [Fragment.tree,Fragment.work,value_bits] using
      (Within.one start).seq (digits_run n.bits wire stack)

private def flagF : Bool → Fragment
  | false => .nil
  | true => .pair .nil .nil

private def chainF {α} (enc : α → Fragment) : List α → Fragment
  | [] => .nil
  | x::xs => .pair (enc x) (chainF enc xs)

private def fracF (f : Fraction) : Fragment :=
  .pair .nil (.pair (flagF f.negative) (.pair (chainF flagF f.num) (.pair (chainF flagF f.den) .nil)))

private def cellF {n} (x : OrdinaryRationalExactWork.Key n × Fraction) : Fragment :=
  .pair (.pair (.key x.1.1.val) (.key x.1.2.val)) (fracF x.2)

def packet {n} (data : Input n) : Fragment := .pair (.key n) (chainF cellF data)

private theorem chain_tree {α} (f : α → Fragment) (g : α → Tree) (h : ∀ a,(f a).tree=g a) (xs : List α) :
    (chainF f xs).tree = chain g xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [chainF,chain,Fragment.tree,h,ih]

private theorem flag_tree (b : Bool) : (flagF b).tree = flag b := by cases b <;> rfl

theorem packet_tree {n} (data : Input n) : (packet data).tree = argument data := by
  unfold packet argument
  simp only [Fragment.tree]
  congr 1
  apply chain_tree
  intro x
  simp only [cellF,cell,fracF,fraction,Fragment.tree,flag_tree,chain_tree flagF flag flag_tree]

private def tokens : Fragment → Nat
  | .nil => 1
  | .pair l r => tokens l + tokens r + 1
  | .key n => 1+n.bits.length

private theorem token_count (p : Fragment) (tail : List Token) : (p.wire tail).length=tokens p+tail.length := by
  induction p generalizing tail with
  | nil => simp [Fragment.wire,tokens,Nat.add_comm]
  | pair l r il ir =>
    simp only [Fragment.wire,tokens,il,ir,List.length_cons]
    omega
  | key n => simp only [Fragment.wire,tokens,List.length_cons,digits_length]; omega

private theorem word_tokens (bs : Word) : bs.length+1≤tokens (chainF flagF bs) := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    cases b <;> simp only [List.length_cons,chainF,tokens,flagF] <;> omega

/-- The measured rational payload is bounded by the actual external tape
length, including both binary keys. Thus polynomial time in the former
also gives polynomial time in the number of external symbols. -/
theorem wire_payload {n} (data : Input n) : payload data ≤ ((packet data).wire []).length := by
  have h : payload data ≤ tokens (chainF cellF data) := by
    induction data with
    | nil => exact Nat.zero_le _
    | cons x xs ih =>
      have a := word_tokens x.2.num
      have b := word_tokens x.2.den
      change x.2.num.length+x.2.den.length+2+payload xs ≤ tokens (cellF x)+tokens (chainF cellF xs)+1
      simp only [cellF,fracF,tokens]
      omega
  rw [token_count]
  simp only [packet,tokens,List.length_nil,Nat.add_zero]
  omega

private theorem key_work (n : Nat) : (Fragment.key n).work ≤ 3*n+1 := by
  have len : n.bits.length≤n := by rw [Nat.size_eq_bits_len,Nat.size_le]; exact Nat.lt_two_pow _
  have := digitCost_le n.bits
  rw [value_bits] at this
  simp only [Fragment.work]
  omega

private theorem word_work (bs : Word) : (chainF flagF bs).work ≤ 4*bs.length+1 := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    cases b <;> simp only [chainF,flagF,Fragment.work,List.length_cons] <;> omega

private theorem cell_work {n} (x : OrdinaryRationalExactWork.Key n × Fraction) :
    (cellF x).work ≤ 6*n + 4*(x.2.num.length+x.2.den.length) + 15 := by
  have hx := key_work x.1.1.val
  have hy := key_work x.1.2.val
  simp only [Fragment.work] at hx hy
  have := x.1.1.isLt
  have := x.1.2.isLt
  have a := word_work x.2.num
  have b := word_work x.2.den
  have sg : (flagF x.2.negative).work ≤ 3 := by cases x.2.negative <;> decide
  dsimp only [cellF,fracF,Fragment.work]
  omega

private theorem cells_work {n} (data : Input n) :
    (chainF cellF data).work ≤ (6*n+16)*payload data+1 := by
  induction data with
  | nil => simp [chainF,Fragment.work,payload,inputVolume]
  | cons x xs ih =>
    have one := cell_work x
    have delta : payload (x::xs) = x.2.num.length + x.2.den.length + 2 + payload xs := rfl
    change (cellF x).work + (chainF cellF xs).work + 1 ≤ (6*n+16)*payload (x::xs)+1
    rw [delta]
    nlinarith [Nat.zero_le (n*x.2.num.length),Nat.zero_le (n*x.2.den.length)]

theorem packet_work {n} (data : Input n) (w : RationalInput.Instance n) (h : Represents data w) :
    (packet data).work ≤ 30*(payload data+1)^2 := by
  have bound := Differential751Polynomial.city_count data w h
  have a := key_work n
  have b := cells_work data
  change (Fragment.key n).work + (chainF cellF data).work + 1 ≤ _
  nlinarith [Nat.mul_le_mul_right (payload data) bound]

/-- At exit the stack has one tree: the unary dimension and the input in
its original row order, including both keys, the sign and every bit. -/
theorem load {n} (data : Input n) (w : RationalInput.Instance n) (h : Represents data w) :
    Within tick (read (Fragment.wire (packet data) []) .nil)
      (read [] (.pair (argument data) .nil)) (30*(payload data+1)^2) := by
  have run := fragment_run (packet data) [] .nil
  rw [packet_tree] at run
  exact run.mono (packet_work data w h)
end PrimitiveInput
#print axioms PrimitiveInput.load
