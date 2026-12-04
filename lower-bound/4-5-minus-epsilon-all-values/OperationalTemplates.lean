import Operational751Dispatch
import OrdinaryTemplateSetup

/-! Build the short-row template library from an empty stack and the cutoff.
The order of permutations is significant: the subsequent winner function can
break ties by position. The insertion worker represents the source prefix
continuation by a reversed list, and applies one cons per transition. -/
namespace OperationalTemplates
open OperationalTrace (Within)
open Operational751Dispatch (Leaf Port)
open OrdinaryInternalRouteWork (Patterns patterns)
open OrdinaryTemplateSetup (prepare cost)
open private rangeFrom from OrdinaryRepairBitWork
open private insertBits block aux template all from OrdinaryTemplateSetup
abbrev Row := List Nat
abbrev Library := List Patterns
inductive Frame where
  | digit (v : Nat) | permute | topRow (xs : Row)
  | restore (x y : Nat) (rev : Row) | emit (y : Nat) (tail : Row) (out : Patterns)
  | expand (x : Nat) (tail y : Row) | picks
  | others (x : Nat) (xs pre : Row) | gather (x : Nat) (xs pre : Row) (rest : Patterns)
  | rest (i k : Nat) | prepend (p : Patterns)
inductive Control where
  | range (v n : Nat) | row (xs : Row)
  | applyPrefix (rev suffix : Row)
  | insert (x : Nat) (tail : Row) (acc : Patterns) (ys rev : Row) | inserted (tail : Row) (acc : Patterns)
  | block (x : Nat) (tail : Row) (acc ys : Patterns)
  | aux (xs pre : Row) | template (i : Nat) | patterns (p : Patterns)
  | all (i k : Nat) | library (lib : Library) | invalid
abbrev State := Control × List Frame
def start (K : Nat) : State := (.all 0 K,[])

def step : State → State
  | (.range _ 0,k) => (.row [],k)
  | (.range v (n+1),k) => (.range (v+1) n,.digit v::k)
  | (.row xs,.digit v::k) => (.row (v::xs),k)
  | (.applyPrefix [] suffix,k) => (.row suffix,k)
  | (.applyPrefix (y::rev) suffix,k) => (.applyPrefix rev (y::suffix),k)
  | (.insert _ tail acc [] _,k) => (.inserted tail acc,k)
  | (.insert x tail acc (y::ys) rev,k) => (.insert x tail acc ys (y::rev),.restore x y rev::k)
  | (.inserted t acc,.restore x y rev::k) => (.applyPrefix rev (x::y::t),.emit y t acc::k)
  | (.row xs,.emit y t acc::k) => (.inserted (y::t) (xs::acc),k)
  | (.block _ _ acc [],k) => (.patterns acc,k)
  | (.block x tail acc (y::ys),k) => (.block x tail acc ys,.expand x tail y::k)
  | (.patterns t,.expand x tail y::k) => (.insert x tail t y [],.picks::k)
  | (.inserted _ acc,.picks::k) => (.patterns acc,k)
  | (.aux [] _,k) => (.patterns [],k)
  | (.aux (x::xs) pre,k) => (.aux xs (x::pre),.others x xs pre::k)
  | (.patterns rest,.others x xs pre::k) => (.aux pre [],.gather x xs pre rest::k)
  | (.patterns more,.gather x xs pre rest::k) => (.block x xs rest (pre::more),k)
  | (.template i,k) => (.range 0 i,.permute::k)
  | (.row ids,.permute::k) => (.aux ids [],.topRow ids::k)
  | (.patterns ts,.topRow ids::k) => (.patterns (ids::ts),k)
  | (.all _ 0,k) => (.library [],k)
  | (.all i (l+1),k) => (.template i,.rest (i+1) l::k)
  | (.patterns p,.rest i l::k) => (.all i l,.prepend p::k)
  | (.library lib,.prepend p::k) => (.library (p::lib),k)
  | (.library lib,[]) => (.library lib,[])
  | _ => (.invalid,[])
private abbrev Run (a b : Control) (k : List Frame) (u : Nat) := Within step (a,k) (b,k) u
private abbrev one (s : State) := Within.single (step:=step) s

private theorem range_steps (v n : Nat) (k : List Frame) : Run (.range v n) (.row (rangeFrom v n).1) k (rangeFrom v n).2 := by
  induction n generalizing v k with
  | zero => exact one _
  | succ n ih =>
    apply (((one (.range v (n+1),k)).seq (ih (v+1) (.digit v::k))).seq (one _)).mono
    simp only [rangeFrom]; omega

private def applyPrefix : Row → Row → Row×Nat
  | [],xs => (xs,1)
  | y::rev,xs => let t := applyPrefix rev (y::xs); (t.1,t.2+2)

private theorem prefix_steps (rev xs : Row) (k : List Frame) : Run (.applyPrefix rev xs) (.row (applyPrefix rev xs).1) k (applyPrefix rev xs).2 := by
  induction rev generalizing xs with
  | nil => exact one _
  | cons y rev ih =>
    apply ((one (.applyPrefix (y::rev) xs,k)).seq (ih (y::xs))).mono
    simp only [applyPrefix]; omega

private theorem insert_steps (x : Nat) (tail : Row) (acc : Patterns) (ys rev : Row) (k : List Frame) :
    let t := insertBits x tail acc ys (applyPrefix rev)
    Run (.insert x tail acc ys rev) (.inserted t.1.1 t.1.2) k t.2 := by
  induction ys generalizing rev k with
  | nil => exact (one _).mono (by decide : 1≤2)
  | cons y ys ih =>
    let t := insertBits x tail acc ys (applyPrefix (y::rev))
    let f := applyPrefix rev (x::y::t.1.1)
    have a := (one (.insert x tail acc (y::ys) rev,k)).seq (ih (y::rev) (.restore x y rev::k))
    have b := (a.seq (one _)).seq (prefix_steps rev (x::y::t.1.1) (.emit y t.1.1 t.1.2::k))
    change Run _ (.inserted (y::t.1.1) (f.1::t.1.2)) k (t.2+f.2+7)
    apply (b.seq (one _)).mono
    change 1+t.2+1+f.2+1 ≤ t.2+f.2+7; omega

private theorem block_steps (x : Nat) (tail : Row) (acc ys : Patterns) (k : List Frame) :
    Run (.block x tail acc ys) (.patterns (block x tail acc ys).1) k (block x tail acc ys).2 := by
  induction ys generalizing k with
  | nil => exact one _
  | cons y ys ih =>
    let t := block x tail acc ys
    have a := (one (.block x tail acc (y::ys),k)).seq (ih (.expand x tail y::k))
    have b := (a.seq (one _)).seq (insert_steps x tail t.1 y [] (.picks::k))
    apply (b.seq (one _)).mono
    change 1+t.2+1+(insertBits x tail t.1 y (applyPrefix [])).2+1 ≤ t.2+(insertBits x tail t.1 y (applyPrefix [])).2+3
    omega

private theorem aux_steps : ∀ xs pre : Row, ∀ k : List Frame,
    Run (.aux xs pre) (.patterns (aux xs pre).1) k (aux xs pre).2 := by
  refine List.permutationsAux.rec (fun pre k => ?_) ?_
  · rw [aux]; exact one _
  · intro x xs pre ih more k
    let rest := aux xs (x::pre)
    let extra := aux pre []
    have a := (one (.aux (x::xs) pre,k)).seq (ih (.others x xs pre::k))
    have b := (a.seq (one _)).seq (more (.gather x xs pre rest.1::k))
    have z := (b.seq (one _)).seq (block_steps x xs rest.1 (pre::extra.1) k)
    rw [aux]
    apply z.mono
    change 1+rest.2+1+extra.2+1+(block x xs rest.1 (pre::extra.1)).2 ≤
      rest.2+extra.2+(block x xs rest.1 (pre::extra.1)).2+6; omega

private theorem template_steps (i : Nat) (k : List Frame) :
    Run (.template i) (.patterns (template i).1) k (template i).2 := by
  let ids := (rangeFrom 0 i).1
  have a := (one (.template i,k)).seq (range_steps 0 i (.permute::k))
  have b := (a.seq (one _)).seq (aux_steps ids [] (.topRow ids::k))
  apply (b.seq (one _)).mono
  change 1+(rangeFrom 0 i).2+1+(aux ids []).2+1 ≤ (rangeFrom 0 i).2+(aux ids []).2+3; omega

private theorem all_steps (i l : Nat) (k : List Frame) :
    Run (.all i l) (.library (all i l).1) k (all i l).2 := by
  induction l generalizing i k with
  | zero => exact one _
  | succ l ih =>
    let head := template i
    have a := (one (.all i (l+1),k)).seq (template_steps i (.rest (i+1) l::k))
    have b := (a.seq (one _)).seq (ih (i+1) (.prepend head.1::k))
    apply (b.seq (one _)).mono
    simp only [all]; omega

theorem run (K : Nat) : Within step (start K) (.library (patterns K),[]) (cost K) := by
  rw [←OrdinaryTemplateSetup.prepare_eq]; exact all_steps 0 K []

def leaf : Leaf Nat Library where
  Memory := State
  instruction
    | .inl K => .inl (start K)
    | .inr (.library lib,[]) => .inr lib
    | .inr s => .inl (step s)

theorem call (K : Nat) : leaf.Call K (patterns K) (cost K+2) := by
  have r := Within.lift (outer:=leaf.step) Port.work (by
    rintro ⟨c,k⟩; cases c <;> cases k <;> first | exact Or.inl rfl | exact Or.inr rfl) (run K)
  exact (((Within.single (step:=leaf.step) (.start K)).seq r).seq (Within.single _)).mono (by omega)

/-- Small executable regressions compare the actual output order, including
all ties and duplicates, to the independently defined library. -/
private def smoke (K : Nat) :=
  match step^[(cost K)] (start K) with
  | (.library rows,[]) => rows == patterns K
  | _ => false
#guard (List.range 6).all smoke
end OperationalTemplates
#print axioms OperationalTemplates.run
#print axioms OperationalTemplates.call
