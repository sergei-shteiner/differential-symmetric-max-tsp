import OrdinaryTightRainbowExternal
import OrdinaryExteriorTreeLocal
import OrdinaryExteriorTreePermutations
import OrdinaryExteriorTreeForests

/-! Read monochromatic degrees, physical port groups, and child blocks
from the identifiers of the original crossings. -/
namespace OrdinaryExteriorTreeDegree
open OrdinaryColors OrdinaryTriangleQuotient OrdinaryTightRainbowExternal Finset
open OrdinaryExteriorTreePermutations (Tree EndsMatch parentIndex)
open OrdinaryExteriorTreeForests (child)
variable {b : Nat}

abbrev ID (es : List Edge) := Fin es.length

def incident (es : List Edge) (p : Nat → Fin b) (v : Fin b) :=
  (List.finRange es.length).filter (fun j : ID es => decide (p es[j.val].1=v ∨ p es[j.val].2=v))

def site (es : List Edge) (p : Nat → Fin b) (g : Nat → Nat) (v : Fin b) (j : ID es) :=
  if p es[j.val].1=v then g es[j.val].1 else g es[j.val].2

def neighbor (es : List Edge) (p : Nat → Fin b) (v : Fin b) (j : ID es) : Nat :=
  if p es[j.val].1=v then (p es[j.val].2).val else (p es[j.val].1).val

def ids (es : List Edge) (color : ID es → Fin 5) (i : Fin 5) :=
  (List.finRange es.length).filter (fun j => decide (color j=i))

def edges (es : List Edge) (color : ID es → Fin 5) (i : Fin 5) := (ids es color i).map es.get

def Caps (es : List Edge) (p : Nat → Fin b) (g : Nat → Nat) := ∀v,
  (incident es p v).length≤10 ∧ (∀u,((incident es p v).filter (fun e => site es p g v e==u)).length≤5) ∧
  ∀u,((incident es p v).filter (fun e => neighbor es p v e==u)).length≤5

private theorem degree_count (es : List Edge) (p : Nat → Fin b) (loopless : ∀j : ID es,p es[j.val].1≠p es[j.val].2)
    (v : Fin b) (xs : List (ID es)) :
    OrdinaryTriangleQuotient.degree v.val ((xs.map es.get).map (project (fun x => (p x).val)))=
      (xs.filter (fun j : ID es => decide (p es[j.val].1=v ∨ p es[j.val].2=v))).length := by
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    have ne := loopless j
    have inc : incidence v.val (project (fun x => (p x).val) (es.get j))=
        (if p es[j.val].1=v ∨ p es[j.val].2=v then 1 else 0) := by
      by_cases a : p es[j.val].1=v <;> by_cases q : p es[j.val].2=v <;>
        simp_all [incidence,project,Fin.val_inj]
    rw [List.map_cons,List.map_cons,OrdinaryTriangleQuotient.degree,inc,ih,List.filter_cons]
    split <;> simp_all [Nat.add_comm]

private theorem first_site (es : List Edge) (p : Nat → Fin b) (g : Nat → Nat)
    (loopless : ∀j : ID es,p es[j.val].1≠p es[j.val].2) (j : ID es) (u : Nat) (endp : u=es[j.val].1 ∨ u=es[j.val].2) :
    j∈incident es p (p u) ∧ site es p g (p u) j=g u := by
  rcases endp with rfl|rfl <;> simp [incident,site,loopless j]

def Proper (es : List Edge) (p : Nat → Fin b) (g : Nat → Nat) (color : ID es → Fin 5) :=
  ∀v,∀e∈incident es p v,∀f∈incident es p v,color e=color f →
    (site es p g v e=site es p g v f ∨ neighbor es p v e=neighbor es p v f) → e=f

/-- Distinct local site colours give distinct group endpoints in the
entire physical forest, including across different blocks. -/
theorem group_ports (es : List Edge) (p : Nat → Fin b) (g : Nat → Nat)
    (coherent : ∀u v,g u=g v → p u=p v) (loopless : ∀j : ID es,p es[j.val].1≠p es[j.val].2)
    (color : ID es → Fin 5) (proper : Proper es p g color) (i : Fin 5) :
    ((endpoints (edges es color i)).map g).Nodup := by
  let pair (j : ID es) := [g es[j.val].1,g es[j.val].2]
  change ((endpoints ((ids es color i).map es.get)).map g).Nodup
  rw [endpoints,List.flatMap_map,List.map_flatMap]
  change ((ids es color i).flatMap pair).Nodup
  apply List.nodup_flatMap.mpr
  constructor
  · intro j _
    have ne : g es[j.val].1≠g es[j.val].2 := fun eq => loopless j (coherent _ _ eq)
    simp [pair,ne]
  · apply ((List.nodup_finRange es.length).filter _).imp_of_mem
    intro j k hj hk diff
    apply List.disjoint_left.mpr
    intro t ht hs
    have lift (e : ID es) (mem : t∈pair e) : ∃u,(u=es[e.val].1 ∨ u=es[e.val].2) ∧ g u=t := by
      simp only [pair,List.mem_cons,List.mem_nil_iff,or_false] at mem
      exact mem.elim (fun h => ⟨_,Or.inl rfl,h.symm⟩) (fun h => ⟨_,Or.inr rfl,h.symm⟩)
    obtain ⟨u,eu,gu⟩ := lift j ht
    obtain ⟨v,ev,gv⟩ := lift k hs
    have pj := first_site es p g loopless j u eu
    have pk := first_site es p g loopless k v ev
    have eq := gu.trans gv.symm
    have block := coherent u v eq
    rw [←block] at pk
    have colorJ : color j=i := of_decide_eq_true (List.mem_filter.mp hj).2
    have colorK : color k=i := of_decide_eq_true (List.mem_filter.mp hk).2
    exact diff (proper (p u) j pj.1 k pk.1 (colorJ.trans colorK.symm) (.inl (pj.2.trans (eq.trans pk.2.symm))))

/-- Port counts on local incidence lists are the degrees of the actual
projected physical outputs. Labels outside `Fin b` have degree zero. -/
theorem block_degrees (es : List Edge) (p : Nat → Fin b) (loopless : ∀j : ID es,p es[j.val].1≠p es[j.val].2)
    (color : ID es → Fin 5) (cap : ∀v i,((incident es p v).filter (fun j => decide (color j=i))).length≤2)
    (i : Fin 5) (v : Nat) : OrdinaryTriangleQuotient.degree v ((edges es color i).map (project (fun x => (p x).val)))≤2 := by
  by_cases hv : v<b
  · let block : Fin b:=⟨v,hv⟩
    obtain h := degree_count es p loopless block (ids es color i)
    have bound := cap block i
    simp only [incident,ids,List.filter_filter,Bool.and_comm] at bound h
    exact h.le.trans bound
  · have zero (xs : List Edge) : OrdinaryTriangleQuotient.degree v (xs.map (project (fun x => (p x).val)))=0 := by
      induction xs with
      | nil => rfl
      | cons e xs ih =>
        have a := (p e.1).isLt; have b := (p e.2).isLt
        simp [OrdinaryTriangleQuotient.degree,incidence,project,ih,show (p e.1).val≠v by omega,show (p e.2).val≠v by omega]
    rw [zero]; decide

/-- Take the higher-ranked endpoint of a physical occurrence as its child. -/
def high (p : Nat → Fin b) (e : Edge) : Fin b := if p e.1<p e.2 then p e.2 else p e.1

def low (p : Nat → Fin b) (e : Edge) : Fin b := if p e.1<p e.2 then p e.1 else p e.2

private theorem high_info (es : List Edge) (p : Nat → Fin b) (j : ID es) (ne : p es[j.val].1≠p es[j.val].2) :
    j∈incident es p (high p es[j.val]) ∧ neighbor es p (high p es[j.val]) j=(low p es[j.val]).val := by
  by_cases lt : p es[j.val].1<p es[j.val].2 <;> simp [high,low,neighbor,incident,lt,ne]

/-- One parent per child implies child uniqueness in every colour, since
the interfaces to any single neighbour already have distinct colours. -/
theorem children (es : List Edge) (p : Nat → Fin b) (g : Nat → Nat) (loopless : ∀j : ID es,p es[j.val].1≠p es[j.val].2)
    (parents : ∀j k : ID es,high p es[j.val]=high p es[k.val] → low p es[j.val]=low p es[k.val])
    (color : ID es → Fin 5) (proper : Proper es p g color) (i : Fin 5) :
    (((edges es color i).map (project (fun x => (p x).val))).map (child id)).Nodup := by
  have actual (j : ID es) : child id (project (fun x => (p x).val) (es.get j))=(high p es[j.val]).val := by
    unfold child project high
    dsimp only [id_eq,List.get_eq_getElem]
    by_cases h : p es[j.val].1<p es[j.val].2
    · have h' : (p es[j.val].1).val<(p es[j.val].2).val := h
      rw [if_pos h,if_pos h']
    · have h' : ¬(p es[j.val].1).val<(p es[j.val].2).val := h
      rw [if_neg h,if_neg h']
  let pulled (j : ID es) := (high p es[j.val]).val
  have nd : ((ids es color i).map pulled).Nodup := by
    apply ((List.nodup_finRange es.length).filter _).map_on
    intro j hj k hk eq
    have h := Fin.ext eq
    have x := high_info es p j (loopless j)
    have y := high_info es p k (loopless k)
    have h' := parents j k h
    rw [←h] at y
    apply proper _ j x.1 k y.1
    · exact (of_decide_eq_true (List.mem_filter.mp hj).2).trans (of_decide_eq_true (List.mem_filter.mp hk).2).symm
    · exact Or.inr (x.2.trans ((congrArg Fin.val h').trans y.2.symm))
  simpa only [edges,List.map_map,Function.comp_def,actual,pulled] using nd

private theorem bundle_data (es : List Edge) (p : Nat → Fin b) (tree : Tree (ID es) b) (ends : EndsMatch es p tree)
    (v : Fin b) (a : Fin v.val) (xs : List (ID es)) (atV : tree v=some (a,xs)) (j : ID es) (hj : j∈xs) :
    let t:=parentIndex v a
    high p es[j.val]=v ∧ low p es[j.val]=t ∧ j∈incident es p v ∧ neighbor es p v j=t.val ∧
      j∈incident es p t ∧ neighbor es p t j=v.val := by
  have lt : parentIndex v a < v := a.isLt
  have rev := lt.asymm
  have ne := lt.ne
  have ne' := lt.ne'
  have reached := ends v a xs atV j hj
  change (p es[j.val].1=v ∧ p es[j.val].2=parentIndex v a) ∨ (p es[j.val].2=v ∧ p es[j.val].1=parentIndex v a) at reached
  rcases reached with ⟨x,y⟩|⟨y,x⟩ <;> simp only [high,low,incident,neighbor,x,y,lt,rev,if_pos,if_neg,
    List.mem_filter,List.mem_finRange,true_and,eq_self_iff_true,true_or,or_true,ne,ne'] <;> simp

/-- The synchronized local colour assigned to each input occurrence. -/
def color (es : List Edge) (p : Nat → Fin b) (g : Nat → Nat) (tree : Tree (ID es) b) : ID es → Fin 5 :=
  OrdinaryExteriorTreePermutations.edgeColor es p tree (OrdinaryExteriorTreeLocal.localColor (incident es p) (site es p g) (neighbor es p))

/-- Each row retains the order of the input occurrences. -/
def palette (es : List Edge) (p : Nat → Fin b) (g : Nat → Nat) (tree : Tree (ID es) b) :=
  edges es (color es p g tree)

/-- Actual five-colour geometry from numeric bounds at each support-tree node. -/
theorem flexible (es : List Edge) (p : Nat → Fin b) (g : Nat → Nat) (tree : Tree (ID es) b)
    (coherent : ∀u v,g u=g v → p u=p v) (cover : (OrdinaryExteriorTreePermutations.occurrences tree).Perm (List.finRange es.length))
    (ends : EndsMatch es p tree) (sites : ∀v u,((incident es p v).filter (fun j => site es p g v j==u)).length≤5)
    (bundles : ∀v u,((incident es p v).filter (fun j => neighbor es p v j==u)).length≤5) :
    let out:=palette es p g tree; let proj:=project (fun x => (p x).val)
    ((List.finRange 5).flatMap out).Perm es ∧ (∀j : ID es,p es[j.val].1≠p es[j.val].2) ∧
      ∀i, (∀v,(incident es p v).length≤10 → ((incident es p v).filter (fun j => decide (color es p g tree j=i))).length≤2) ∧
        (((out i).map proj).map (child id)).Nodup ∧ ((endpoints (out i)).map g).Nodup := by
  let inc:=incident es p; let s:=site es p g; let q:=neighbor es p
  let loc:=OrdinaryExteriorTreeLocal.localColor inc s q; let col:=color es p g tree
  have nd (v : Fin b) : (inc v).Nodup := (List.nodup_finRange es.length).filter _
  have each (v : Fin b) := OrdinaryExteriorTreeLocal.proper inc s q v (nd v) (sites v) (bundles v)
  have distinct : OrdinaryExteriorTreePermutations.Distinct tree loc := by
    intro v a xs hv
    have big := (List.nodup_flatMap.mp (cover.nodup_iff.mpr (List.nodup_finRange _))).1 v (by simp)
    have nx : xs.Nodup := by simpa only [OrdinaryExteriorTreePermutations.bundle,hv,Option.map_some,Option.getD_some] using big
    have get (j) (hj : j∈xs) := bundle_data es p tree ends v a xs hv j hj
    exact ⟨OrdinaryExteriorTreeLocal.bundle_nodup inc s q v (nd _) (sites v) (bundles v) xs nx
      (fun j hj => (get j hj).2.2.1) _ (fun j hj => (get j hj).2.2.2.1),
      OrdinaryExteriorTreeLocal.bundle_nodup inc s q _ (nd _) (sites _) (bundles _) xs nx
      (fun j hj => (get j hj).2.2.2.2.1) _ (fun j hj => (get j hj).2.2.2.2.2)⟩
  have whereIs (j : ID es) : ∃(v : Fin b) (a : Fin v.val) (xs : List (ID es)),tree v=some (a,xs) ∧ j∈xs := by
    have member := cover.mem_iff.mpr (List.mem_finRange j)
    obtain ⟨v,_,hit⟩ := List.mem_flatMap.mp member
    cases hv : tree v with
    | none => simp [OrdinaryExteriorTreePermutations.bundle,hv] at hit
    | some t => obtain ⟨a,xs⟩ := t; exact ⟨v,a,xs,hv,by simpa [OrdinaryExteriorTreePermutations.bundle,hv] using hit⟩
  have parent (j : ID es) : ((tree (high p es[j.val])).map (fun d => parentIndex (high p es[j.val]) d.1))=some (low p es[j.val]) := by
    obtain ⟨v,a,xs,atV,hj⟩ := whereIs j
    have d := bundle_data es p tree ends v a xs atV j hj
    rw [d.1,d.2.1,atV]; rfl
  have uniqueParent (j k : ID es) (eq : high p es[j.val]=high p es[k.val]) : low p es[j.val]=low p es[k.val] := by
    have same := parent j
    rw [eq,parent k] at same
    exact (Option.some.inj same).symm
  have loopless (j : ID es) : p es[j.val].1≠p es[j.val].2 := by
    obtain ⟨v,a,xs,atV,hj⟩ := whereIs j
    have lt : parentIndex v a < v := a.isLt
    rcases ends v a xs atV j hj with h|h <;> change p es[j].1≠p es[j].2 <;> rw [h.1,h.2]
    · exact lt.ne'
    · exact lt.ne
  have covers (v : Fin b) (e : ID es) (he : e∈inc v) : v=p es[e].1 ∨ v=p es[e].2 := by
    have mem : p es[e].1=v ∨ p es[e].2=v := of_decide_eq_true (List.mem_filter.mp he).2
    exact mem.imp Eq.symm Eq.symm
  have proper : Proper es p g col := by
    intro v e he f hf eq clash
    have ae := OrdinaryExteriorTreePermutations.at_incident es p tree loc distinct cover ends e v (covers v e he)
    have af := OrdinaryExteriorTreePermutations.at_incident es p tree loc distinct cover ends f v (covers v f hf)
    by_contra ne
    exact (each v) e he f hf ne clash ((OrdinaryExteriorTreePermutations.table_injective tree loc v) (ae.symm.trans (eq.trans af)))
  have count (v : Fin b) (small : (inc v).length≤10) (i : Fin 5) : ((inc v).filter (fun j => decide (col j=i))).length≤2 := by
    apply OrdinaryExteriorTreePermutations.incident_limit es p tree loc distinct cover ends v (inc v) (covers v) 2 _ i
    intro c
    exact (OrdinaryExteriorTreeLocal.correct inc s q v (nd v) small (sites v) (bundles v)).2 c
  let tagged := (List.finRange es.length).map (fun j => (col j,es.get j))
  have account := OrdinaryTightRainbowExternal.partition tagged
  have row (i : Fin 5) : links tagged i=edges es col i := by
    simp only [tagged,links,edges,ids,List.filter_map,List.map_map,Function.comp_def]
  rw [funext row] at account
  simp only [tagged,List.map_map,Function.comp_def,List.finRange_map_get] at account
  exact ⟨account,loopless,fun i => ⟨fun v hv => count v hv i,
    children es p g loopless uniqueParent col proper i,group_ports es p g coherent loopless col proper i⟩⟩


theorem geometry (es : List Edge) (p : Nat → Fin b) (g : Nat → Nat) (tree : Tree (ID es) b)
    (coherent : ∀u v,g u=g v → p u=p v) (cover : (OrdinaryExteriorTreePermutations.occurrences tree).Perm (List.finRange es.length))
    (ends : EndsMatch es p tree) (caps : Caps es p g) :
    let out:=palette es p g tree; let proj:=project (fun x => (p x).val)
    ((List.finRange 5).flatMap out).Perm es ∧ (∀j : ID es,p es[j.val].1≠p es[j.val].2) ∧
      ∀i, (∀v, OrdinaryTriangleQuotient.degree v ((out i).map proj)≤2) ∧
        (((out i).map proj).map (child id)).Nodup ∧ ((endpoints (out i)).map g).Nodup := by
  obtain ⟨bill,loop,rows⟩ := flexible es p g tree coherent cover ends (fun v => (caps v).2.1) (fun v => (caps v).2.2)
  exact ⟨bill,loop,fun i => ⟨block_degrees es p loop _ (fun v j => (rows j).1 v (caps v).1) i,(rows i).2⟩⟩

end OrdinaryExteriorTreeDegree
#print axioms OrdinaryExteriorTreeDegree.group_ports
#print axioms OrdinaryExteriorTreeDegree.block_degrees
#print axioms OrdinaryExteriorTreeDegree.children

#print axioms OrdinaryExteriorTreeDegree.geometry

#print axioms OrdinaryExteriorTreeDegree.flexible
