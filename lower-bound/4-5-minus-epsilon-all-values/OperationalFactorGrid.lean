import OperationalTourWinner
import OrdinaryRoundedTableWork

/-! Scan every ordered pair of in-range city indices. The diagonal comparison
uses unary city labels. All matrix reads and signed comparisons use the
bit/list machine. Ties resolve exactly as in the source, including the choice
of representation when two different bit strings denote the same integer. -/
namespace OperationalFactorGrid
open OperationalTrace (Within)
open CenterBitDistances (Number lessEq zero)
open OrdinaryTourBitWork (Matrix read)
open OrdinaryRoundedTableWork (cell maximum indices)
open private scan from OrdinaryRoundedTableWork

inductive Layer where
  | rows (m : Matrix) (ids : List Nat)
  | cols (m : Matrix) (i : Nat)
inductive Frame where
  | cons (v : Nat)
  | beginRows (m : Matrix)
  | rowTail (layer : Layer) (rest : List Nat)
  | old (x : Number)
  | checkSign
inductive Control where
  | indices (n : Nat)
  | ids (xs : List Nat)
  | scan (layer : Layer) (xs : List Nat)
  | fetch (layer : Layer) (a : Nat)
  | diagonal (m : Matrix) (i j a b : Nat)
  | readBits (s : OperationalTourWinner.State)
  | pick (a b : Number) (s : OperationalTourWinner.State)
  | number (v : Number)
  | invalid
abbrev State := Control × List Frame

def startMax (n : Nat) (m : Matrix) : State := (.indices n,[.beginRows m])
def startCell (m : Matrix) (i j : Nat) : State := (.diagonal m i j i j,[])
private def readStart (m : Matrix) (i j : Nat) : Control := .readBits (.row m i j,[])
private def pickStart (a b : Number) : Control := .pick a b (.less a b,[])

def step : State → State
  | (.indices 0,k) => (.ids [],k)
  | (.indices (n+1),k) => (.indices n,.cons n::k)
  | (.ids xs,.cons a::k) => (.ids (a::xs),k)
  | (.ids xs,.beginRows m::k) => (.scan (.rows m xs) xs,k)
  | (.scan _ [],k) => (.number zero,k)
  | (.scan layer (a::xs),k) => (.fetch layer a,.rowTail layer xs::k)
  | (.fetch (.cols m i) j,k) => (.diagonal m i j i j,k)
  | (.fetch (.rows m ids) i,k) => (.scan (.cols m i) ids,k)
  | (.diagonal _ _ _ 0 0,k) => (.number zero,k)
  | (.diagonal m i j (_+1) 0,k) | (.diagonal m i j 0 (_+1),k) => (readStart m i j,.checkSign::k)
  | (.diagonal m i j (a+1) (b+1),k) => (.diagonal m i j a b,k)
  | (.readBits (.num v,[]),k) => (.number v,k)
  | (.readBits s,k) => (.readBits (OperationalTourWinner.step s),k)
  | (.number x,.checkSign::k) => (pickStart zero x,k)
  | (.number x,.rowTail layer xs::k) => (.scan layer xs,.old x::k)
  | (.number y,.old x::k) => (pickStart x y,k)
  | (.pick a b (.flag ok,[]),k) => (.number (if ok then b else a),k)
  | (.pick a b s,k) => (.pick a b (OperationalTourWinner.step s),k)
  | (.number v,[]) => (.number v,[])
  | _ => (.invalid,[])

private abbrev Run (a b : Control) (k : List Frame) (u : Nat) := Within step (a,k) (b,k) u
private abbrev next (s : State) := Within.single (step:=step) s

private theorem pick_steps (a b : Number) (k : List Frame) :
    Run (pickStart a b) (.number (if (lessEq a b).1 then b else a)) k (3*(lessEq a b).2+1) := by
  have t := Within.lift (outer:=step) (fun s => (Control.pick a b s,k)) (by
    rintro ⟨ctl,stack⟩; cases ctl <;> cases stack <;> first
      | exact Or.inl rfl
      | exact Or.inr rfl
      | (rename_i v; cases v <;> exact Or.inr rfl))
    (OperationalTourWinner.less_steps a b [])
  exact t.seq (next _)

private theorem read_steps (m : Matrix) (i j : Nat) (k : List Frame) :
    Run (readStart m i j) (.number (read m i j).1) k ((read m i j).2+1) := by
  have t := Within.lift (outer:=step) (fun s => (Control.readBits s,k)) (by
    rintro ⟨ctl,stack⟩; cases ctl <;> cases stack <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalTourWinner.read_steps m i j [])
  exact t.seq (next _)

private def afterDiag (m : Matrix) (i j a b : Nat) (k : List Frame) : State :=
  if a=b then (.number zero,k) else (readStart m i j,.checkSign::k)

private theorem diag_steps (m : Matrix) (i j a b : Nat) (k : List Frame) :
    Within step (.diagonal m i j a b,k) (afterDiag m i j a b k) (a+1) := by
  induction a generalizing b with
  | zero => cases b <;> exact next _
  | succ a ih => cases b with
    | zero => exact (next _).mono (by omega)
    | succ b => simpa only [afterDiag,Nat.succ.injEq] using
        (Within.enter (a:=(Control.diagonal m i j (a+1) (b+1),k)) (ih b))

private theorem cell_run (m : Matrix) (n i j : Nat) (hi : i<n) (hj : j<n) (k : List Frame) :
    Run (.diagonal m i j i j) (.number (cell n m i j).1) k ((n+3)*(cell n m i j).2) := by
  have d := diag_steps m i j i j k
  by_cases same : i=j
  · simp only [afterDiag,if_pos same] at d
    have no : ¬(i<n ∧ j<n ∧ i≠j) := fun h => h.2.2 same
    simp only [cell,if_neg no]
    exact d.mono (by omega)
  · simp only [afterDiag,if_neg same] at d
    have r := read_steps m i j (.checkSign::k)
    have c := pick_steps zero (read m i j).1 k
    simp only [cell,if_pos (show i<n ∧ j<n ∧ i≠j from ⟨hi,hj,same⟩)]
    apply (((d.seq r).seq (next _)).seq c).mono
    simp only [Nat.add_mul,Nat.mul_add]; omega

theorem cell_steps (m : Matrix) (n i j : Nat) (hi : i<n) (hj : j<n) :
    Within step (startCell m i j) (.number (cell n m i j).1,[]) ((n+3)*(cell n m i j).2) :=
  cell_run m n i j hi hj []

private theorem list_ids (n : Nat) (k : List Frame) :
    Run (.indices n) (.ids (indices n).1) k (indices n).2 := by
  induction n generalizing k with
  | zero => exact next _
  | succ n ih =>
    apply (((next (.indices (n+1),k)).seq (ih (.cons n::k))).seq (next _)).mono
    simp only [indices]; omega

private theorem id_lt {n a : Nat} (h : a ∈ (indices n).1) : a<n := by
  induction n with
  | zero => simp [indices] at h
  | succ n ih =>
    simp only [indices,List.mem_cons] at h
    rcases h with rfl | h
    · omega
    · exact Nat.lt.step (ih h)

private theorem scan_run (n : Nat) (L : Layer) (f : Nat → Number × Nat) (xs : List Nat)
    (fetch : ∀ a ∈ xs, ∀ k, Run (.fetch L a) (.number (f a).1) k ((n+3)*(f a).2+1)) (k : List Frame) :
    Run (.scan L xs) (.number (scan f xs).1) k ((n+3)*(scan f xs).2) := by
  induction xs generalizing k with
  | nil => exact (next _).mono (by simp [scan])
  | cons a xs ih =>
    let x := f a
    let t := scan f xs
    have first := (next (.scan L (a::xs),k)).seq (fetch a (List.mem_cons_self _ _) (.rowTail L xs::k))
    have tail := (first.seq (next _)).seq (ih (fun b h => fetch b (List.mem_cons_of_mem _ h)) (.old x.1::k))
    have c := (tail.seq (next _)).seq (pick_steps x.1 t.1 k)
    apply c.mono
    dsimp only [scan,x,t]; simp only [Nat.mul_add,Nat.add_mul]; omega

theorem maximum_steps (n : Nat) (m : Matrix) :
    Within step (startMax n m) (.number (maximum n m).1,[]) ((n+3)*(maximum n m).2) := by
  let ids := (indices n).1
  have rows := scan_run n (.rows m ids) (fun i => scan (cell n m i) ids) ids (by
    intro i hi k
    apply Within.enter
    apply scan_run
    intro j hj l
    exact Within.enter (cell_run m n i j (id_lt hi) (id_lt hj) l)) []
  have t := ((list_ids n [.beginRows m]).seq (next _)).seq rows
  apply t.mono
  dsimp only [maximum,ids]; simp only [Nat.mul_add,Nat.add_mul]; omega

end OperationalFactorGrid
#print axioms OperationalFactorGrid.cell_steps
#print axioms OperationalFactorGrid.maximum_steps
