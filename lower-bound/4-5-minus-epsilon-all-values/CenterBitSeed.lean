import CenterBitScaling
import Solver

/-! Build the starting cyclic factor for centering. The program walks
one city forward per shift, wraps at n, and counts visits to each column.
Binary city names and the initial row/column lists are generated explicitly. -/
namespace CenterBitSeed
open RationalBitPreparation (Word)
open CenterBitDistances (zero)
open CenterBitReaders (Cell Cells cells occupancy)
open CenterBitScaling (mapMeter mapMeter_spec)
open CenterComplete (seedMatrix shift)
open CenterFactor (total)
open FourFifthsSolver (vertices vertex_values)
open private value_bits from RationalBitPreparation

private def inc : Word → Word × Nat
  | [] => ([true],2)
  | false::xs => (true::xs,3)
  | true::xs => let t := inc xs; (false::t.1,t.2+3)

private theorem inc_bits (n : Nat) : (inc n.bits).1=(n+1).bits := by
  induction n using Nat.binaryRec' with
  | z => simp [inc]
  | f b n hn ih =>
    rw [Nat.bits_append_bit n b hn]
    cases b with
    | false =>
      have eq : Nat.bit false n+1=Nat.bit true n := by simp [Nat.bit_val]
      rw [eq,Nat.bits_append_bit n true (by simp)]
      rfl
    | true =>
      have eq : Nat.bit true n+1=Nat.bit false (n+1) := by simp [Nat.bit_val]; omega
      rw [eq,Nat.bits_append_bit (n+1) false (by omega)]
      exact congrArg (false::·) ih

private theorem inc_work (xs : Word) : (inc xs).2≤3*xs.length+3 := by
  induction xs with
  | nil => decide
  | cons a xs ih => cases a <;> simp [inc,Nat.mul_add]; omega

private def code : Nat → Word × Nat
  | 0 => ([],1)
  | k+1 => let a := code k; let b := inc a.1; (b.1,a.2+b.2+2)

theorem bits_length (n : Nat) : n.bits.length≤n+1 := by
  rw [Nat.size_eq_bits_len,Nat.size_le]
  exact Nat.lt_of_succ_lt (Nat.lt_two_pow (n+1))

private theorem code_spec (n : Nat) : (code n).1=n.bits ∧ (code n).2≤4*(n+1)^2 := by
  induction n with
  | zero => simp [code]
  | succ n ih =>
    have c := inc_work n.bits
    have l := bits_length n
    simp only [code,ih.1,inc_bits]
    exact ⟨True.intro,by nlinarith only [ih.2,c,l]⟩

def key {n : Nat} (i : Fin n) : Word := i.val.bits

theorem key_injective (n : Nat) : Function.Injective (@key n) := by
  intro i j e
  apply Fin.ext
  exact (value_bits i.val).symm.trans ((congrArg RationalBitPreparation.value e).trans (value_bits j.val))

theorem key_length {n : Nat} (i : Fin n) : (key i).length≤n := (bits_length i.val).trans i.isLt

private def cityEq : Nat → Nat → Bool × Nat
  | 0,0 => (true,2)
  | 0,_+1 | _+1,0 => (false,2)
  | a+1,b+1 => let c := cityEq a b; (c.1,c.2+2)

private theorem city_spec (a b : Nat) : (cityEq a b).1=decide (a=b) ∧ (cityEq a b).2≤2*(a+1) := by
  induction a generalizing b with
  | zero => cases b <;> simp [cityEq]
  | succ a ih =>
    cases b with
    | zero => simp [cityEq]
    | succ b => obtain ⟨eq,c⟩ := ih b; simp [cityEq,eq]; omega

structure State where
  city : Nat
  count : Nat
  work : Nat

private def walk (n i j : Nat) : Nat → State
  | 0 => ⟨i,0,1⟩
  | k+1 =>
    let t := walk n i j k
    let atEnd := cityEq (t.city+1) n
    let next := if atEnd.1 then 0 else t.city+1
    let hit := cityEq j next
    ⟨next,if hit.1 then t.count+1 else t.count,t.work+atEnd.2+hit.2+6⟩

private theorem walk_spec {n i j : Nat} (iv : i<n) (jv : j<n) (d : Nat) (dv : d<n) :
    (walk n i j d).city=shift n i d ∧
    ((walk n i j d).count : Int)=total (List.range d) (fun k => if shift n i (k+1)=j then 1 else 0) ∧
    (walk n i j d).work≤1+d*(4*n+10) := by
  induction d with
  | zero => simp [walk,shift,iv,total]
  | succ d ih =>
    have old := ih (by omega)
    let t := walk n i j d
    let next := if (cityEq (t.city+1) n).1 then 0 else t.city+1
    have cur : t.city < n := by
      change (walk n i j d).city<n; rw [old.1]; unfold shift; split <;> omega
    have step : next=shift n i (d+1) := by
      dsimp only [next,t]
      rw [(city_spec _ _).1,old.1]
      simp only [decide_eq_true_eq,shift]
      split_ifs <;> omega
    have headCost := (city_spec (t.city+1) n).2
    have hitCost := (city_spec j next).2
    have sum := old.2.1
    have prev := old.2.2
    change (t.count : Int)=_ at sum
    change t.work≤_ at prev
    change next=_ ∧ ((if (cityEq j next).1 then t.count+1 else t.count : Nat) : Int)=_ ∧
      t.work+(cityEq (t.city+1) n).2+(cityEq j next).2+6≤_
    refine ⟨step,?_,by rw [Nat.add_mul,Nat.one_mul]; omega⟩
    rw [List.range_succ]
    simp only [total,List.map_append,List.map_singleton,List.sum_append,List.sum_singleton] at sum ⊢
    rw [(city_spec j next).1,step]
    by_cases h : j=shift n i (d+1)
    · simp [h,sum]
    · simp [h,Ne.symm h,sum]

private def flag : Nat → Option Bool
  | 0 => some false
  | 1 => some true
  | _+2 => none

private theorem flag_spec (k : Nat) : flag k=occupancy (k : Int) := by
  cases k with
  | zero => rfl
  | succ a =>
    cases a with
    | zero => rfl
    | succ b =>
      have h0 : ((b+2 : Nat) : Int) ≠ 0 := by omega
      have h1 : ((b+2 : Nat) : Int) ≠ 1 := by omega
      change none = (if ((b+2 : Nat) : Int)=0 then some false else if ((b+2 : Nat) : Int)=1 then some true else none)
      rw [if_neg h0,if_neg h1]

private def seedCell (n d : Nat) (i j : Fin n) : Cell × Nat :=
  let t := walk n i.val j.val d
  (⟨zero,flag t.count⟩,t.work+3)

private theorem seed_cell {n d : Nat} (deg : d<n) (i j : Fin n) :
    (seedCell n d i j).1=⟨zero,occupancy (seedMatrix n d i j)⟩ ∧
    (seedCell n d i j).2≤4+d*(4*n+10) := by
  obtain ⟨_,cnt,cost⟩ := walk_spec i.isLt j.isLt d deg
  change ((walk n i.val j.val d).count : Int)=seedMatrix n d i j at cnt
  dsimp only [seedCell]
  rw [flag_spec,cnt]
  exact ⟨rfl,by omega⟩

private def makeVerts (n : Nat) : (k : Nat) → k≤n → List (Fin n) → List (Fin n) × Nat
  | 0,_,acc => (acc,1)
  | k+1,h,acc => let t := makeVerts n k (by omega) (⟨k,by omega⟩::acc); (t.1,t.2+3)

private theorem make_spec (n k : Nat) (h : k≤n) (acc : List (Fin n)) :
    ((makeVerts n k h acc).1.map Fin.val)=List.range k++acc.map Fin.val ∧
    (makeVerts n k h acc).2=3*k+1 := by
  induction k generalizing acc with
  | zero => simp [makeVerts]
  | succ k ih =>
    let i : Fin n := ⟨k,by omega⟩
    have ⟨eq,c⟩ := ih (by omega) (i::acc)
    simp only [makeVerts,List.range_succ,List.append_assoc,List.singleton_append]
    exact ⟨eq,by change (makeVerts n k _ (i::acc)).2+3 = _; omega⟩

private def ids (n : Nat) := makeVerts n n (Nat.le_refl n) []

private theorem ids_spec (n : Nat) : (ids n).1=vertices n ∧ (ids n).2=3*n+1 := by
  obtain ⟨eq,c⟩ := make_spec n n (Nat.le_refl n) []
  refine ⟨?_,c⟩
  apply List.map_injective_iff.mpr Fin.val_injective
  rw [vertex_values]; simpa [ids] using eq

def cellBudget (n d : Nat) := 4+d*(4*n+10)
def codeBudget (n : Nat) := 4*(n+1)^2
def rowBudget (n d : Nat) := n*(cellBudget n d+codeBudget n+3)+1
def budget (n d : Nat) := 3*n+1+n*(rowBudget n d+codeBudget n+3)+2

private def row (n d : Nat) (vs : List (Fin n)) (i : Fin n) :=
  mapMeter (fun j => let v := seedCell n d i j; let k := code j.val; ((k.1,v.1),v.2+k.2+1)) vs

def seedProgram (n d : Nat) : Cells × Nat :=
  let vs := ids n
  let all := mapMeter (fun i => let t := row n d vs.1 i; let k := code i.val; ((k.1,t.1),t.2+k.2+1)) vs.1
  (all.1,vs.2+all.2+1)

theorem seed_spec (n d : Nat) (degree : d<n) :
    (seedProgram n d).1=cells (vertices n) key (fun _ _ => zero) (seedMatrix n d) ∧
    (seedProgram n d).2≤budget n d := by
  let vs := vertices n
  have length' : vs.length=n := by simpa [vs] using congrArg List.length (vertex_values n)
  have codes (x : Fin n) : (code x.val).2≤codeBudget n := by
    refine (code_spec x.val).2.trans ?_; unfold codeBudget; gcongr; exact x.isLt.le
  let item (i j : Fin n) := let v := seedCell n d i j; let k := code j.val; ((k.1,v.1),v.2+k.2+1)
  have each (i j : Fin n) : (item i j).2 ≤ cellBudget n d+codeBudget n+1 := by
    dsimp only [item]
    have := (seed_cell degree i j).2; have := codes j; unfold cellBudget; omega
  have rows (i : Fin n) :
      (row n d vs i).1 = vs.map (fun j => (key j,⟨zero,occupancy (seedMatrix n d i j)⟩)) ∧
      (row n d vs i).2≤rowBudget n d := by
    obtain ⟨eq,c⟩ := mapMeter_spec (item i) vs (cellBudget n d+codeBudget n+1) (fun j _ => each i j)
    refine ⟨eq.trans ?_,?_⟩
    · apply List.map_congr_left; intro j _
      simp [item,key,(code_spec j.val).1,(seed_cell degree i j).1]
    · rw [length'] at c; exact c
  let outer (i : Fin n) := let t := row n d vs i; let k := code i.val; ((k.1,t.1),t.2+k.2+1)
  have bound (i : Fin n) : (outer i).2≤rowBudget n d+codeBudget n+1 := by
    dsimp only [outer]; have := (rows i).2; have := codes i; omega
  have ⟨eq,c⟩ := mapMeter_spec outer vs (rowBudget n d+codeBudget n+1) (fun i _ => bound i)
  simp only [seedProgram,(ids_spec n).1,(ids_spec n).2]
  change (mapMeter outer vs).1=_ ∧ 3*n+1+(mapMeter outer vs).2+1≤_
  refine ⟨eq.trans ?_,?_⟩
  · apply List.map_congr_left; intro i _; simp [outer,key,(code_spec i.val).1,(rows i).1]
  · rw [length'] at c; unfold budget; nlinarith only [c]

end CenterBitSeed
#print axioms CenterBitSeed.key_injective
#print axioms CenterBitSeed.key_length
#print axioms CenterBitSeed.seed_spec
