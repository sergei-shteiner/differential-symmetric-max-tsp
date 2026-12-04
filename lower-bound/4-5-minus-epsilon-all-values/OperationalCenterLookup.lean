import OperationalTrace
import CenterBitReaders

/-! Physical lookups used in both the centering optimizer and the
cycle detector. Keys are compared one bit at a time; each missed
association advances one cell in the serialized table. -/
namespace OperationalCenterLookup
open OperationalTrace (Within)
open RationalBitPreparation (Word)
open CenterBitReaders (wordEq lookup Cell Cells readCell)
open CenterBitDistances (zero)

inductive EqState where
  | test (left right : Word)
  | done (b : Bool)

def eqStep : EqState → EqState
  | .test [] [] => .done true
  | .test (x::xs) (y::ys) => if x=y then .test xs ys else .done false
  | .test _ _ => .done false
  | .done b => .done b

theorem eq_steps (x y : Word) :
    Within eqStep (.test x y) (.done (wordEq x y).1) (wordEq x y).2 := by
  induction x generalizing y with
  | nil => cases y <;> exact Within.single _
  | cons a xs ih =>
    cases y with
    | nil => exact Within.single _
    | cons b ys =>
      by_cases h : a=b
      · subst b
        have t := Within.enter (a := EqState.test (a::xs) (a::ys))
          (show Within eqStep (eqStep _) _ _ by simpa [eqStep] using ih ys)
        simp only [wordEq,if_true]
        exact t.mono (by omega)
      · have t := Within.single (step := eqStep) (.test (a::xs) (b::ys))
        simp [eqStep,wordEq,h] at t ⊢
        exact t.mono (by decide)

inductive Lookup (α : Type) where
  | scan (fallback : α) (key : Word) (entries : List (Word × α))
  | compare (fallback : α) (key : Word) (value : α) (tail : List (Word × α)) (sub : EqState)
  | done (value : α)

def lookupStep {α} : Lookup α → Lookup α
  | .scan f _ [] => .done f
  | .scan f key ((k,v)::xs) => .compare f key v xs (.test key k)
  | .compare _ _ v _ (.done true) => .done v
  | .compare f key _ tail (.done false) => .scan f key tail
  | .compare f key v tail sub => .compare f key v tail (eqStep sub)
  | .done v => .done v

theorem lookup_steps {α} (f : α) (key : Word) (xs : List (Word × α)) :
    Within lookupStep (.scan f key xs) (.done (lookup f key xs).1) (2*(lookup f key xs).2) := by
  induction xs with
  | nil => exact (Within.single _).mono (by simp [lookup])
  | cons a xs ih =>
    rcases a with ⟨k,v⟩
    have cmp := Within.lift (outer := lookupStep) (Lookup.compare f key v xs)
      (fun s => by cases s with
        | test l r => exact Or.inl rfl
        | done b => exact Or.inr rfl)
      (eq_steps key k)
    have enter := (Within.single (step := lookupStep) (.scan f key ((k,v)::xs))).seq cmp
    cases b : (wordEq key k).1 with
    | true =>
      rw [b] at enter
      have t := enter.seq (Within.single (step := lookupStep) (.compare f key v xs (.done true)))
      simp only [lookup,b,if_true]
      exact t.mono (by omega)
    | false =>
      rw [b] at enter
      have t := (enter.seq (Within.single (step := lookupStep) (.compare f key v xs (.done false)))).seq ih
      simp only [lookup,b,Bool.false_eq_true,if_false]
      exact t.mono (by omega)

inductive State where
  | rows (v : Word) (sub : Lookup (List (Word × Cell)))
  | cols (sub : Lookup Cell)
  | done (c : Cell)

def start (table : Cells) (u v : Word) : State := .rows v (.scan [] u table)

def step : State → State
  | .rows v (.done row) => .cols (.scan ⟨zero,none⟩ v row)
  | .rows v s => .rows v (lookupStep s)
  | .cols (.done c) => .done c
  | .cols s => .cols (lookupStep s)
  | .done c => .done c

theorem cell_steps (table : Cells) (u v : Word) :
    Within step (start table u v) (.done (readCell table u v).1) (2*(readCell table u v).2) := by
  let r := lookup [] u table
  let c := lookup (⟨zero,none⟩ : Cell) v r.1
  have rows := Within.lift (outer := step) (State.rows v)
    (fun s => by cases s <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (lookup_steps ([] : List (Word × Cell)) u table)
  have cols := Within.lift (outer := step) State.cols
    (fun s => by cases s <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (lookup_steps (⟨zero,none⟩ : Cell) v r.1)
  have t := ((rows.seq (Within.single (step := step) (.rows v (.done r.1)))).seq cols).seq
    (Within.single (step := step) (.cols (.done c.1)))
  apply t.mono
  dsimp only [readCell,r]; omega
end OperationalCenterLookup
#print axioms OperationalCenterLookup.cell_steps
