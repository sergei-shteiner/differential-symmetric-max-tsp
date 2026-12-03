import OrdinaryColors
import Mathlib.Data.List.Perm.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

/-! A local forest on three physical cities may contain both a two-city
path and an isolated city. Such a colour can accommodate three distinct
pins. Labels 0,1,2 name the cities; arbitrary names may be substituted. -/
namespace OrdinaryExteriorTriangleTwelve
open OrdinaryColors PathSplice
open scoped BigOperators

abbrev Color := Fin 5
abbrev City := Fin 3

def stock : List Edge := [(0,1),(0,1),(0,2),(0,2),(1,2),(1,2)]

/-- Use the free color at city zero for the two-edge path through zero.
The four other colors receive the remaining four individual copies. -/
def row (middle : City) (free i : Color) : Forest :=
  let a := middle.val
  let b := (middle+1).val
  let c := (middle+2).val
  match (i-free).val with
  | 0 => [.chain b [a] c]
  | 1 => [.chain a [] b,.single c]
  | 2 => [.chain a [] c,.single b]
  | _ => [.chain b [] c,.single a]

def innerDegree (middle : City) (free i : Color) (v : City) :=
  ((classEdges (row middle free i)).flatMap (fun e => [e.1,e.2])).count v.val

theorem certificate : ∀(middle : City) (free : Color),
    ((List.finRange 5).flatMap (fun i => classEdges (row middle free i))).Perm stock ∧
    (∀ i : Color, (cities (row middle free i)).Perm [0,1,2]) ∧
    ∀ (i : Color) (v : City), innerDegree middle free i v+(if i=free ∧ v=middle then 0 else 1)≤2 := by decide

/-- Only one free position among all fifteen is required. The other
fourteen positions may each contain one external incidence. -/
theorem valid (pins : Color → City → Nat) (distinct : ∀i v,pins i v≤1)
    (middle : City) (free : Color) (unused : pins free middle=0) :
    ((List.finRange 5).flatMap (fun i => classEdges (row middle free i))).Perm stock ∧
    (∀i : Color,(cities (row middle free i)).Perm [0,1,2]) ∧
    ∀i v,innerDegree middle free i v+pins i v≤2 := by
  obtain ⟨bag,spans,caps⟩ := certificate middle free
  refine ⟨bag,spans,?_⟩
  intro i v
  apply (Nat.add_le_add_left _ _).trans (caps i v)
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩ := h
    exact unused.le
  · exact distinct i v

/-- In particular, twelve distinct requests always leave an admissible
five-forest decomposition. The same proof works with fourteen requests. -/
theorem of_fourteen (pins : Color → City → Nat) (distinct : ∀i v,pins i v≤1)
    (room : (∑i,∑v,pins i v)≤14) :
    ∃ (middle : City) (free : Color),
      ((List.finRange 5).flatMap (fun i => classEdges (row middle free i))).Perm stock ∧
      (∀i : Color,(cities (row middle free i)).Perm [0,1,2]) ∧
      ∀i v,innerDegree middle free i v+pins i v≤2 := by
  have hole : ∃(v : City) (i : Color), pins i v=0 := by
    by_contra! no
    have ones (i : Color) (v : City) : pins i v=1 := by have := no v i; have := distinct i v; omega
    simp only [ones,Finset.sum_const,Finset.card_univ,Fintype.card_fin] at room
    exact (by decide : ¬ (5 • (3 • (1:Nat))≤14)) room
  obtain ⟨v,i,unused⟩ := hole
  exact ⟨v,i,valid pins distinct v i unused⟩

/-- With one external incidence in every city, the three local degrees
leave room for only one internal copy. This bound even allows multiple
copies of a side within a color. -/
theorem one_only (ab ac bc : Nat)
    (A : ab+ac+1≤2) (B : ab+bc+1≤2) (C : ac+bc+1≤2) : ab+ac+bc≤1 := by omega

/-- Incidence capacity alone rules out five local forests when all
fifteen positions are occupied. Each side requires two copies. -/
theorem saturated (ab ac bc : Color → Nat) (A : ∀i,ab i+ac i+1≤2)
    (B : ∀i,ab i+bc i+1≤2) (C : ∀i,ac i+bc i+1≤2)
    (AB : (∑i,ab i)=2) (AC : (∑i,ac i)=2) (BC : (∑i,bc i)=2) : False := by
  have cap := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => one_only (ab i) (ac i) (bc i) (A i) (B i) (C i))
  simp only [Finset.sum_add_distrib,AB,AC,BC,Finset.sum_const,Finset.card_univ,Fintype.card_fin] at cap
  exact (by decide : ¬ (2+2+2≤5 • (1:Nat))) cap

end OrdinaryExteriorTriangleTwelve
#print axioms OrdinaryExteriorTriangleTwelve.valid
#print axioms OrdinaryExteriorTriangleTwelve.saturated
#print axioms OrdinaryExteriorTriangleTwelve.of_fourteen
