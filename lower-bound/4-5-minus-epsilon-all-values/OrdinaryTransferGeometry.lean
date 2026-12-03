import OrdinaryTransferRows
import OrdinaryTransferAssignment
import OrdinaryExteriorMatchingTour

/-! Simultaneous accounting for the five-batch transfers. The red forest
receives each transferred edge. The blue forest gets the remaining pieces
of the cover and exposes every centre of a requested batch. -/
namespace OrdinaryTransferGeometry
open OrdinaryColors OrdinaryTransferMoves OrdinaryTransferRows OrdinaryTwoColors OrdinaryGlobalForests PathSplice
open private located endpoint_mem from OrdinaryGlobalForests

structure Forests where
  red : Forest
  blue : Forest

def travel (plan : List Nat → Fin 5) (f : Forest) : List (List Nat) → Forests
  | [] => ⟨f,[]⟩
  | r::rs =>
    let shift:=step f r (plan r)
    let tail:=travel plan shift.out rs
    ⟨tail.red,residual r shift.links ++ tail.blue⟩

structure Covers (plan : List Nat → Fin 5) (f : Forest) (rs : List (List Nat)) (z : Forests) : Prop where
  red_cities : (cities z.red).Perm (cities f)
  blue_cities : (cities z.blue).Perm rs.flatten
  edges : (classEdges z.red++classEdges z.blue).Perm (classEdges f++rs.flatMap circuit)
  opened : ∀r∈rs,∀h : 3≤r.length,∀v∈centers r h (plan r),available z.blue v
  blocks : ∀p∈z.blue,∃r∈rs,∀v∈p.vertices,v∈r

private theorem left_free {f g : Forest} {v} (h : available f v) : available (f++g) v := by
  obtain ⟨p,hp,e⟩ := h; exact ⟨p,List.mem_append_left _ hp,e⟩
private theorem right_free {f g : Forest} {v} (h : available g v) : available (f++g) v := by
  obtain ⟨p,hp,e⟩ := h; exact ⟨p,List.mem_append_right _ hp,e⟩

theorem travel_spec (plan : List Nat → Fin 5) (f : Forest) (rs : List (List Nat)) (simple : rs.flatten.Nodup)
    (sizes : ∀r∈rs,3≤r.length) (avail : ∀v∈rs.flatten,available f v) :
    Covers plan f rs (travel plan f rs) := by
  induction rs generalizing f with
  | nil => exact ⟨.refl _,.nil,by simp [travel,classEdges],by simp,by simp [travel]⟩
  | cons r rs ih =>
    obtain ⟨nd,ns,disj⟩ := List.nodup_append.mp simple
    let m:=step f r (plan r)
    let p:=residual r m.links
    let tail:=travel plan m.out rs
    have cut := step_spec f r (plan r) (sizes r (.head _)) nd (fun v mem => avail _ (List.mem_append_left _ mem))
    have rest := ih m.out ns (fun s hs => sizes s (.tail _ hs)) (fun v mem => cut.old v
      (fun hr => List.disjoint_left.mp disj hr mem) (avail _ (List.mem_append_right _ mem)))
    change Covers plan f (r::rs) ⟨tail.red,p++tail.blue⟩
    constructor
    · exact rest.red_cities.trans cut.cities_perm
    · exact (show cities (p++tail.blue)=cities p++cities tail.blue from List.flatMap_append ..) ▸
        cut.blue_cities.append rest.blue_cities
    · apply Multiset.coe_eq_coe.mp
      have a := Multiset.coe_eq_coe.mpr cut.red
      have b := Multiset.coe_eq_coe.mpr cut.blue
      have c := Multiset.coe_eq_coe.mpr rest.edges
      change ((classEdges tail.red++classEdges (p++tail.blue) : List Edge) : Multiset Edge)=_
      change (((classEdges p++m.links.map OrdinaryExchangeRuns.canonical) : List Edge) : Multiset Edge)=_ at b
      change ((classEdges m.out : List Edge) : Multiset Edge)=_ at a
      change (((classEdges tail.red++classEdges tail.blue) : List Edge) : Multiset Edge)=_ at c
      simp only [show classEdges (p++tail.blue)=classEdges p++classEdges tail.blue from List.flatMap_append ..,
        List.flatMap_cons,←Multiset.coe_add] at *
      calc _ = ((classEdges tail.red:Multiset Edge)+(classEdges tail.blue:Multiset Edge))+(classEdges p:Multiset Edge) := by ac_rfl
           _ = ((classEdges f:Multiset Edge)+(rs.flatMap circuit:Multiset Edge))+
               ((classEdges p:Multiset Edge)+(m.links.map OrdinaryExchangeRuns.canonical:Multiset Edge)) := by rw [c,a]; ac_rfl
           _ = _ := by rw [b]; ac_rfl
    · intro s hs size v hv
      rcases List.mem_cons.mp hs with eq|mem
      · subst s; exact left_free (cut.opened _ hv)
      · exact right_free (rest.opened _ mem size _ hv)
    · intro q hq
      rcases List.mem_append.mp hq with mem|mem
      · exact ⟨r,.head _,fun v hv => cut.blue_cities.mem_iff.mp (List.mem_flatMap.mpr ⟨q,mem,hv⟩)⟩
      · obtain ⟨s,hs,valid⟩ := rest.blocks _ mem; exact ⟨s,.tail _ hs,valid⟩

/-- The city requests the five-batch group of its index inside its row. -/
def rowRequest (r : List Nat) (v : Nat) : Fin 5 :=
  if h : v∈r then group (k:=r.length) ⟨r.indexOf v,List.indexOf_lt_length.mpr h⟩ else 0

def request (rs : List (List Nat)) (owner : Nat → Nat) (v : Nat) : Fin 5 := rowRequest (rs[owner v]?.getD []) v

def planFor (owner : Nat → Nat) (s : Nat → Fin 5) (r : List Nat) := s (owner (r.headD 0))

private theorem pick_row {rs : List (List Nat)} {owner : Nat → Nat}
    (atRow : ∀j : Fin rs.length,∀v∈rs.get j,owner v=j.val) (v : Nat) (h : v∈rs.flatten) :
    ∃r∈rs,v∈r ∧ rs[owner v]?=some r ∧ ∀x∈r,owner x=owner v := by
  obtain ⟨r,hr,hv⟩ := List.mem_flatten.mp h
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hr
  have p := atRow j v hv
  exact ⟨_,List.get_mem ..,hv,by simp [p,List.get_eq_getElem,j.isLt],fun x hx => (atRow j x hx).trans p.symm⟩

theorem requested {rs : List (List Nat)} {f z owner s} (done : Covers (planFor owner s) f rs z)
    (sizes : ∀r∈rs,3≤r.length) (atRow : ∀j : Fin rs.length,∀v∈rs.get j,owner v=j.val)
    (v : Nat) (mem : v∈rs.flatten) (chosen : s (owner v)=request rs owner v) : available z.blue v := by
  obtain ⟨r,hr,hv,get,mono⟩ := pick_row atRow v mem
  let j : Fin r.length:=⟨r.indexOf v,List.indexOf_lt_length.mpr hv⟩
  have getv : r.get j=v := List.indexOf_get _
  have first : r.headD 0∈r := by cases r with | nil => exact False.elim ((List.not_mem_nil v) hv) | cons => exact .head _
  have h : planFor owner s r=group j := by
    unfold planFor; rw [mono _ first,chosen,request,get]; change rowRequest r v=group j; simp [rowRequest,hv,j]
  apply done.opened r hr (sizes r hr) v
  exact List.mem_map.mpr ⟨j,h ▸ offered (sizes r hr) j,getv⟩

private theorem path_owner {rs : List (List Nat)} {f z plan} {owner : Nat → Nat} (done : Covers plan f rs z)
    (simple : rs.flatten.Nodup) (atRow : ∀j : Fin rs.length,∀v∈rs.get j,owner v=j.val)
    (v : Nat) (availablePort : available z.blue v) : owner (pathId z.blue v)=owner v := by
  obtain ⟨p,hp,atV⟩ := availablePort
  obtain ⟨r,hr,sub⟩ := done.blocks p hp
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hr
  have memV := endpoint_mem atV
  have inF : p.first∈p.vertices := by simp [Path.vertices]
  rw [pathId,located (done.blue_cities.nodup_iff.mpr simple) hp memV]
  exact (atRow j _ (sub _ inF)).trans (atRow j _ (sub _ memV)).symm

/-- The accepted portion of a physical matching can be absorbed into
two copies of the residual forest. Its endpoints enter different paths. -/
theorem absorbable {rs : List (List Nat)} {f z owner s} (done : Covers (planFor owner s) f rs z)
    (simple : rs.flatten.Nodup) (sizes : ∀r∈rs,3≤r.length)
    (atRow : ∀j : Fin rs.length,∀v∈rs.get j,owner v=j.val) (es : List Edge)
    (ports : (endpoints es).Nodup) (valid : ∀e∈es,owner e.1≠owner e.2 ∧
      e.1∈rs.flatten ∧ e.2∈rs.flatten ∧ s (owner e.1)=request rs owner e.1 ∧ s (owner e.2)=request rs owner e.2) :
    Absorbable (pathId z.blue) z.blue es := by
  apply absorbable_of_local (done.blue_cities.nodup_iff.mpr simple) ports
  intro e he
  obtain ⟨cross,l,r,sl,sr⟩ := valid e he
  have a := requested done sizes atRow e.1 l sl
  have b := requested done sizes atRow e.2 r sr
  exact ⟨a,b,fun p => cross ((path_owner done simple atRow _ a).symm.trans ((congrArg owner p).trans (path_owner done simple atRow _ b)))⟩

end OrdinaryTransferGeometry
#print axioms OrdinaryTransferGeometry.travel_spec
#print axioms OrdinaryTransferGeometry.absorbable
