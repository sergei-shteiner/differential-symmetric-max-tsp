import OrdinaryUncoveredRimPaths
import OrdinaryTightKiteSearch

/-! A deterministic search through at most |r|^5 tuples of rim cuts. -/
namespace OrdinaryUncoveredRimSearch
open OrdinaryUncoveredRimHall OrdinaryUncoveredRimPaths OrdinaryGlobalForests OrdinaryColors
  OrdinaryTwoColors OrdinaryTightKiteSearch PathSplice Finset
open private dfs complete sound from OrdinaryTightKiteSearch

def Valid (r : List Nat) (bag : List Edge) (requested : Finset (Fin 5)) (site : Fin 5 → Nat) (f : Table) :=
  (∀i,(f i).vertices.Perm r) ∧ (∀e∈bag,bag.countP (fun a => decide (a=e))≤(fullBag f).countP (fun a => decide (a=e))) ∧
  ∀i∈requested,endpoint (site i) (f i)

instance (r : List Nat) (bag : List Edge) (requested : Finset (Fin 5)) (site : Fin 5 → Nat) (f : Table) :
    Decidable (Valid r bag requested site f) := by unfold Valid endpoint; infer_instance

def search (r : List Nat) (bag : List Edge) (requested : Finset (Fin 5)) (site : Fin 5 → Nat) : Option Table :=
  dfs (fun _ => (cuts r).map Gap.path) (fun f => decide (Valid r bag requested site f))
    (fun _ _ => true) (List.finRange 5) (fun _ => .single 0)

def result (r : List Nat) (bag : List Edge) (requested : Finset (Fin 5)) (site : Fin 5 → Nat) : Table :=
  (search r bag requested site).getD (fun _ => .single 0)

attribute [local instance 2000] instBEqOfDecidableEq

theorem correct (r : List Nat) (nd : r.Nodup) (len : 3≤r.length)
    (H : List Edge) (support : H⊆circuit r) (cap : ∀e∈H,H.count e≤5)
    (density : H.length≤5*(r.length-1)) (requested : Finset (Fin 5)) (site : Fin 5 → Nat)
    (location : ∀i∈requested,site i∈r)
    (degree : ∀i∈requested,load requested site (site i)+(endpoints H).count (site i)≤8) :
    let f := result r H requested site
    (∀i,(f i).vertices.Perm r) ∧ H.Subperm (fullBag f) ∧ ∀i∈requested,endpoint (site i) (f i) := by
  obtain ⟨f,live,span,inc,ends⟩ := cut_paths r nd len H support cap density requested site location degree
  have ct (xs : List Edge) (e : Edge) : xs.count e=xs.countP (fun a => decide (a=e)) := by
    rw [List.count_eq_countP]; rfl
  have good : Valid r H requested site f := ⟨span,fun e _ => by
    rw [←ct,←ct]; exact inc.count_le e,ends⟩
  have found : (search r H requested site).isSome=true :=
    complete _ (fun g => decide (Valid r H requested site g)) (fun _ _ => true) f
      (decide_eq_true good) live (fun _ _ _ => rfl) _ _ (by intro j absent; simp at absent)
  cases eq : search r H requested site with
  | none => simp [eq] at found
  | some g =>
    have yes : Valid r H requested site g := of_decide_eq_true (sound _ _ _ _ _ _ eq)
    simpa only [result,eq,Option.getD_some] using And.intro yes.1
      (And.intro (List.subperm_ext_iff.mpr (fun e he => by simpa only [ct] using yes.2.1 e he)) yes.2.2)

theorem frontier (r : List Nat) (len : 3≤r.length) : ((cuts r).map Gap.path).length^5 = r.length^5 := by
  have n := congrArg List.length (cuts_keys r (by omega))
  have m : (circuit r).length=r.length := by simpa using cover_length [r]
  simp only [List.length_map] at n ⊢
  rw [n,m]

end OrdinaryUncoveredRimSearch
#print axioms OrdinaryUncoveredRimSearch.correct
#print axioms OrdinaryUncoveredRimSearch.frontier
