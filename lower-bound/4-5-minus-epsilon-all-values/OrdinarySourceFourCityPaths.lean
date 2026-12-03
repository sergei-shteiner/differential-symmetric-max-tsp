import OrdinaryFourCityPaths
import OrdinarySourceOrientation
import OrdinarySourcePhysicalDensity
import OrdinarySquareWireClasses
import Mathlib.Data.Finset.Sort

/-! Exact local path decompositions for tight four-city sets of the source multigraph. -/
namespace OrdinarySourceFourCityPaths
open OrdinaryFactor OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryRelaxedCover
  OrdinaryColors OrdinaryCutDensity OrdinaryFiveSimpleSource OrdinarySourceForestDensity
  OrdinarySourceOrientation TourAlgorithm PathSplice
set_option maxHeartbeats 1200000

/-- All physical copies of each of the listed edge types. -/
private def copies (H es : List Edge) := es.flatMap (fun e => List.replicate (H.count e) e)

private theorem copies_perm (H es : List Edge) (nd : es.Nodup) :
    (copies H es).Perm (H.filter (·∈es)) := by
  apply List.perm_iff_count.mpr
  intro z
  have agree (xs : List Edge) : @List.count _ instBEqOfDecidableEq z xs = xs.count z := by
    induction xs with
    | nil => rfl
    | cons x xs ih => by_cases h : x=z <;> simp_all [List.count_cons,instBEqOfDecidableEq]
  rw [agree _,agree _]
  have count (xs : List Edge) (no : xs.Nodup) :
      (copies H xs).count z = if z∈xs then H.count z else 0 := by
    induction xs with
    | nil => simp [copies]
    | cons x xs ih =>
      have hn := List.nodup_cons.mp no
      by_cases hz : x=z
      · subst x; simp [copies,List.count_append,hn.1] at *; exact ih hn
      · simp [copies,List.count_append,Ne.symm hz,hz,List.count_replicate] at *
        exact ih hn.2
  refine (count es nd).trans ?_
  clear count
  induction H with
  | nil => simp
  | cons x xs ih =>
    by_cases h : x∈es <;> by_cases he : x=z <;> by_cases hz : z∈es <;>
      simp_all [List.filter_cons,List.count_cons]

private theorem counts_mass (H es : List Edge) (nd : es.Nodup) :
    (es.map H.count).sum = (H.filter (·∈es)).length := by
  rw [← (copies_perm H es nd).length_eq]
  simp [copies,Function.comp_def]

private theorem inside_cap (H es : List Edge) (nd : es.Nodup) (S : Finset Nat)
    (ok : ∀e∈es,e.1∈S ∧ e.2∈S) :
    (es.map H.count).sum ≤ inner S H := by
  rw [counts_mass _ _ nd]
  induction H with
  | nil => simp [inner]
  | cons e H ih =>
    by_cases a : e∈es
    · obtain ⟨hl,hr⟩ := ok e a
      simpa [inner,List.filter_cons,a,hl,hr] using ih
    · by_cases b : e.1∈S ∧ e.2∈S <;> simp_all [inner,List.filter_cons]
      omega

private theorem star_cap (H es : List Edge) (nd : es.Nodup) (v : Nat)
    (ok : ∀e∈es,e.1=v ∨ e.2=v) :
    (es.map H.count).sum ≤ (endpoints H).count v := by
  rw [counts_mass _ _ nd]
  induction H with
  | nil => simp [endpoints]
  | cons e H ih =>
    have both := ok e
    by_cases a : e∈es <;> by_cases b : e.1=v <;> by_cases c : e.2=v <;>
      simp_all [List.filter_cons,endpoints,List.count_cons,List.count_append] <;> omega

/-- Enumerate the cities in increasing order for the normalized four-vertex theorem. -/
private theorem four_cities {n} (U : Finset (Fin n)) (card : U.card=4) :
    ∃ a b c d : Fin n, U.sort (·≤·)=[a,b,c,d] ∧ a<b ∧ b<c ∧ c<d := by
  have len : (U.sort (·≤·)).length=4 := (Finset.length_sort _).trans card
  have sorted := U.sort_sorted_lt
  generalize U.sort (·≤·)=xs at *
  match xs with
  | [a,b,c,d] =>
    refine ⟨a,b,c,d,rfl,?_,?_,?_⟩ <;>
      simp [List.Sorted,List.pairwise_cons] at sorted <;> tauto
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at len

private def types (a b c d : Nat) : List Edge := [(a,b),(c,d),(a,c),(b,d),(a,d),(b,c)]
private def mult (H : List Edge) (a b c d : Nat) : OrdinaryFourCityPaths.Counts :=
  ⟨H.count (a,b), H.count (c,d), H.count (a,c), H.count (b,d), H.count (a,d), H.count (b,c)⟩

private theorem types_nodup {a b c d : Nat} (l : a<b) (m : b<c) (r : c<d) :
    (types a b c d).Nodup := by simp [types,List.nodup_cons]; omega

private theorem all_types {a b c d : Nat} (l : a<b) (m : b<c) (r : c<d)
    (H : List Edge) (shape : ∀e∈H,e.1<e.2) :
    H.filter (·∈types a b c d) = H.filter (fun e => e.1∈({a,b,c,d} : Finset Nat) ∧ e.2∈({a,b,c,d} : Finset Nat)) := by
  apply List.filter_congr; rintro ⟨u,v⟩ he
  have uv := shape (u,v) he
  apply decide_eq_decide.mpr
  simp [types,Prod.mk.injEq] at *; omega

private theorem enumeration {n} (U : Finset (Fin n)) (a b c d : Fin n)
    (en : U.sort (·≤·)=[a,b,c,d]) : U = {a,b,c,d} := by
  have e := congrArg List.toFinset en
  simpa using e

private theorem fits {n} (H : List Edge)
    (dens : ∀ S : Finset (Fin n), 0<S.card → inner (labels S) H ≤ 5*(S.card-1))
    (deg : ∀v : Fin n, (endpoints H).count v.val ≤ 9)
    (a b c d : Fin n) (ab : a<b) (bc : b<c) (cd : c<d) :
    OrdinaryFourCityPaths.Fits 5 (mult H a b c d) := by
  have ac := lt_trans ab bc
  have bd := lt_trans bc cd
  have ad := lt_trans ac cd
  have ab' : a.val<b.val := ab
  have bc' : b.val<c.val := bc
  have cd' : c.val<d.val := cd
  have within (S : Finset (Fin n)) (es : List Edge) (nd : es.Nodup) (pos : 0<S.card)
      (ok : ∀e∈es,e.1∈labels S ∧ e.2∈labels S) :
      (es.map H.count).sum ≤ 5*(S.card-1) := (inside_cap H es nd _ ok).trans (dens S pos)
  have star (v : Fin n) (es : List Edge) (nd : es.Nodup)
      (ok : ∀e∈es,e.1=v.val ∨ e.2=v.val) :
      (es.map H.count).sum ≤ 9 := (star_cap H es nd v.val ok).trans (deg v)

  have pair (u v : Fin n) (uv : u<v) : H.count (u.val,v.val) ≤ 5 := by
    have cap := within {u,v} [(u.val,v.val)] (by simp) (by simp [uv.ne]) (by simp [labels])
    simpa [uv.ne] using cap
  have triangle (u v t : Fin n) (uv : u<v) (vt : v<t) :
      H.count (u.val,v.val) + H.count (u.val,t.val) + H.count (v.val,t.val) ≤ 10 := by
    have ut := lt_trans uv vt
    have uv' : u.val<v.val := uv
    have vt' : v.val<t.val := vt
    have cap := within {u,v,t} [(u.val,v.val),(u.val,t.val),(v.val,t.val)]
      (by simp [List.nodup_cons]; omega) (by simp [uv.ne,ut.ne,vt.ne]) (by simp [labels])
    simpa [uv.ne,ut.ne,vt.ne,Nat.add_assoc] using cap
  have starA := star a [(a.val,b.val),(a.val,c.val),(a.val,d.val)]
    (by simp [List.nodup_cons]; omega) (by simp)
  have starB := star b [(a.val,b.val),(b.val,d.val),(b.val,c.val)]
    (by simp [List.nodup_cons]; omega) (by simp)
  have starC := star c [(c.val,d.val),(a.val,c.val),(b.val,c.val)]
    (by simp [List.nodup_cons]; omega) (by simp)
  have starD := star d [(c.val,d.val),(b.val,d.val),(a.val,d.val)]
    (by simp [List.nodup_cons]; omega) (by simp)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at starA starB starC starD
  have abc := triangle a b c ab bc
  have abd := triangle a b d ab bd
  have acd := triangle a c d ac cd
  have bcd := triangle b c d bc cd
  exact ⟨pair a b ab,pair c d cd,pair a c ac,pair b d bd,pair a d ad,pair b c bc,by dsimp [mult]; omega⟩

private def site (a b c d : Nat) : Nat → Nat
  | 0 => a | 1 => b | 2 => c | _ => d

private theorem relabel_bag (H : List Edge) {a b c d : Nat} (ab : a<b) (bc : b<c) (cd : c<d) :
    (OrdinaryFourCityPaths.bag (mult H a b c d)).map (OrdinarySquareWireClasses.remap (site a b c d)) =
      copies H (types a b c d) := by
  have ac := lt_trans ab bc
  have ad := lt_trans ac cd
  have bd := lt_trans bc cd
  simp [OrdinaryFourCityPaths.bag,mult,OrdinarySquareWireClasses.remap,site,edge,copies,types,
    Nat.min_eq_left ab.le,Nat.max_eq_right ab.le,Nat.min_eq_left ac.le,Nat.max_eq_right ac.le,
    Nat.min_eq_left ad.le,Nat.max_eq_right ad.le,Nat.min_eq_left bc.le,Nat.max_eq_right bc.le,
    Nat.min_eq_left bd.le,Nat.max_eq_right bd.le,Nat.min_eq_left cd.le,Nat.max_eq_right cd.le,
    List.append_assoc]

attribute [local irreducible] physicalBag

/-- The normalized six edge counts, their source constraints, and the map
back to the four physical city labels. This also applies below saturation. -/
theorem coordinates {n : Nat} (h : 5≤n) (c : First n 2) (m : First n 1)
    (x : Perfect (network (relaxed h c m)) (required (relaxed h c m))) (w : Weights)
    (U : Finset (Fin n)) (card : U.card=4) :
    ∃ (q : OrdinaryFourCityPaths.Counts) (f : Nat → Nat),
      ([0,1,2,3].map f = (U.sort (·≤·)).map Fin.val) ∧
      q.mass=inner (labels U) (physicalBag h c m x w) ∧ OrdinaryFourCityPaths.Fits 5 q ∧
      ((OrdinaryFourCityPaths.bag q).map (OrdinarySquareWireClasses.remap f)).Perm
        ((physicalBag h c m x w).filter (fun e => e.1∈labels U ∧ e.2∈labels U)) := by
  let H := physicalBag h c m x w
  have facts := source_facts h c m x w
  obtain ⟨a,b,t,d,en,ab,bt,td⟩ := four_cities U card
  have setEq : labels U={a.val,b.val,t.val,d.val} := by rw [enumeration U a b t d en]; simp [labels]
  let q := mult H a b t d
  let es := types a b t d
  let f := site a b t d
  have same := all_types (a := a.val) (b := b.val) (c := t.val) (d := d.val) ab bt td H
    (fun e he => (facts.1 e he).1)
  have filter_eq : H.filter (·∈es) = H.filter (fun e => e.1∈labels U ∧ e.2∈labels U) := by
    simpa only [setEq,es] using same
  have nd : es.Nodup := types_nodup ab bt td
  have mass : q.mass = inner (labels U) H := by
    have eq := counts_mass H es nd
    rw [filter_eq] at eq
    change q.mass=(H.filter (fun e => e.1∈labels U ∧ e.2∈labels U)).length
    rw [←eq]
    simp [q,mult,OrdinaryFourCityPaths.Counts.mass,es,types,Nat.add_assoc]
  have good := fits H (fun S pos => by simpa only [H,physicalBag] using (OrdinarySourcePhysicalDensity.physical h c m x w S pos).2)
    facts.2.2 a b t d ab bt td
  refine ⟨q,f,by rw [en]; rfl,mass,good,?_⟩
  have bag := relabel_bag H (a := a.val) (b := b.val) (c := t.val) (d := d.val) ab bt td
  change (OrdinaryFourCityPaths.bag q).map (OrdinarySquareWireClasses.remap f) = copies H es at bag
  rw [←filter_eq,bag]
  exact copies_perm H es nd

/-- Every tight four-city physical set decomposes into five Hamiltonian
paths on its actual cities. Every induced edge occurrence is used exactly once. -/
theorem physical {n : Nat} (h : 5≤n) (c : First n 2) (m : First n 1)
    (x : Perfect (network (relaxed h c m)) (required (relaxed h c m))) (w : Weights)
    (U : Finset (Fin n)) (card : U.card=4) (tight : inner (labels U) (physicalBag h c m x w)=15) :
    ∃ ps : List (Path Nat), ps.length=5 ∧
      (∀p∈ps,p.vertices.Perm ((U.sort (·≤·)).map Fin.val)) ∧
      (ps.flatMap pathEdges).Perm ((physicalBag h c m x w).filter (fun e => e.1∈labels U ∧ e.2∈labels U)) := by
  obtain ⟨q,f,vs,mass,good,bag⟩ := coordinates h c m x w U card
  obtain ⟨ps,len,span,edges⟩ := (OrdinaryFourCityPaths.characterization 5 q (mass.trans tight)).mp good
  refine ⟨ps.map (OrdinarySquareWireClasses.renamed f), by simpa using len, ?_, ?_⟩
  · intro p hp
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hp
    rw [OrdinarySquareWireClasses.nodes_rename,←vs]
    exact (span s hs).map f
  · have renamed : (ps.map (OrdinarySquareWireClasses.renamed f)).flatMap pathEdges =
        (ps.flatMap pathEdges).map (OrdinarySquareWireClasses.remap f) := by
      simp [List.map_flatMap,List.flatMap_map,Function.comp_def,OrdinarySquareWireClasses.edges_rename]
    rw [renamed]
    exact (edges.map (OrdinarySquareWireClasses.remap f)).trans bag

end OrdinarySourceFourCityPaths
#print axioms OrdinarySourceFourCityPaths.physical
#print axioms OrdinarySourceFourCityPaths.coordinates
