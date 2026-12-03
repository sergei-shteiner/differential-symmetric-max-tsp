import OrdinaryTwoColors
import Mathlib.Data.Multiset.Basic

/-! Join the local paths of one color around a ring. If that color omits
at least one link, all retained links belong to an explicit spanning forest.
The active wraparound link can be handled without choosing a new root. -/
namespace OrdinarySquareRingAssembly
open OrdinaryColors OrdinaryTwoColors PathSplice CappedShortLayers

attribute [local instance 2000] instBEqOfDecidableEq

abbrev Step := Bool × Path Nat

def linear (p : Path Nat) : List Step → Path Nat × Forest
  | [] => (p,[])
  | (keep,q)::qs =>
    let t := linear q qs
    if keep then (join p t.1,t.2) else (p,t.1::t.2)

def linksFrom (v : Nat) : List Step → List Edge
  | [] => []
  | (keep,p)::ps =>
    (if keep then [edge v p.first] else []) ++ linksFrom p.last ps

def lastCity (v : Nat) : List Step → Nat
  | [] => v
  | (_,p)::ps => lastCity p.last ps

private def lastOf (p : Path Nat) : Forest → Path Nat
  | [] => p
  | q::ps => lastOf q ps

private theorem last_cons (p q : Path Nat) (qs : Forest) :
    lastOf p (q::qs) = lastOf q qs := rfl

private theorem last_append (p z : Path Nat) (qs : Forest) :
    lastOf p (qs++[z])=z := by
  induction qs generalizing p with
  | nil => rfl
  | cons a xs ih => exact ih a

private theorem last_same (p q : Path Nat) (qs : Forest) (h : p.last=q.last) :
    (lastOf p qs).last=(lastOf q qs).last := by
  cases qs with
  | nil => exact h
  | cons a xs => rw [last_cons,last_cons]

theorem linear_spec (p : Path Nat) (ps : List Step) :
    let (a,t) := linear p ps
    a.first=p.first ∧ (lastOf a t).last=lastCity p.last ps ∧
    cities (a::t)=cities (p::ps.map Prod.snd) ∧
    (classEdges (a::t)).Perm (classEdges (p::ps.map Prod.snd) ++ linksFrom p.last ps) ∧
    ((a::t).length=1 → ∀ e∈ps, e.1=true) := by
  induction ps generalizing p with
  | nil => exact ⟨rfl,rfl,rfl,by simp [linear,linksFrom],by simp⟩
  | cons item ps ih =>
    obtain ⟨k,q⟩ := item
    obtain ⟨a,t,eq⟩ : ∃ a t, linear q ps=(a,t) := ⟨_,_,rfl⟩
    have old := ih q
    simp only [eq] at old
    obtain ⟨af,al,cv,ed,len⟩ := old
    cases k with
    | false =>
      simp only [linear,eq,Bool.false_eq_true,if_false]
      refine ⟨trivial,?_,?_,?_,by simp⟩
      · change (lastOf p (a::t)).last=_
        rw [last_cons]; exact al
      · change p.vertices ++ cities (a::t)=p.vertices ++ cities (q::ps.map Prod.snd)
        rw [cv]
      · change (pathEdges p ++ classEdges (a::t)).Perm _
        simpa [linksFrom,classEdges,List.append_assoc] using List.Perm.append_left (pathEdges p) ed
    | true =>
      simp only [linear,eq,if_true]
      refine ⟨join_first ..,?_,?_,?_,?_⟩
      · exact (last_same (join p a) a t (join_last ..)).trans al
      · change (join p a).vertices ++ cities t = _
        rw [join_vertices,List.append_assoc]
        change p.vertices ++ cities (a::t)=_
        rw [cv]; rfl
      · change (pathEdges (join p a) ++ classEdges t).Perm _
        rw [pathEdges_join,af]
        apply List.perm_iff_count.mpr
        intro e
        have h := ed.count_eq e
        change ((pathEdges a ++ classEdges t).count e) = _ at h
        simp only [linksFrom,if_true,List.singleton_append,List.map_cons,classEdges,List.flatMap_cons,
          List.count_append,List.count_cons] at h ⊢
        omega
      · intro one e he
        rcases List.mem_cons.mp he with rfl|inTail
        · rfl
        · exact len one _ inTail

def close (a : Path Nat) (t : Forest) : Forest :=
  match t.reverse with
  | [] => [a]
  | z::xs => join z a :: xs.reverse

private theorem close_spec (a : Path Nat) (t : Forest) (ne : t≠[]) :
    (cities (close a t)).Perm (cities (a::t)) ∧
      (classEdges (close a t)).Perm (edge (lastOf a t).last a.first :: classEdges (a::t)) := by
  cases rev : t.reverse with
  | nil => have eq := congrArg List.reverse rev; simp_all
  | cons z xs =>
    have eq : t = xs.reverse ++ [z] := by simpa using congrArg List.reverse rev
    have atLast : lastOf a t=z := by
      rw [eq,last_append]
    rw [atLast]
    simp only [close,rev]
    constructor
    · apply List.perm_iff_count.mpr
      intro x
      simp only [eq,cities,List.flatMap_cons,List.flatMap_nil,List.flatMap_append,List.append_nil,
        join_vertices,List.count_append]
      omega
    · apply List.perm_iff_count.mpr
      intro x
      simp only [eq,classEdges,List.flatMap_cons,List.flatMap_nil,List.flatMap_append,List.append_nil,
        pathEdges_join,List.count_append,List.count_cons]
      omega

def assemble (first : Path Nat) (rest : List Step) (wrap : Bool) : Forest :=
  let (a,t) := linear first rest
  if wrap then close a t else a::t

def ringEdges (first : Path Nat) (rest : List Step) (wrap : Bool) :=
  (if wrap then [edge (lastCity first.last rest) first.first] else []) ++
    classEdges (first::rest.map Prod.snd) ++ linksFrom first.last rest

theorem assemble_spec (first : Path Nat) (rest : List Step) (wrap : Bool)
    (breaks : wrap=false ∨ ∃ e∈rest, e.1=false) :
    (cities (assemble first rest wrap)).Perm (cities (first::rest.map Prod.snd)) ∧
    (classEdges (assemble first rest wrap)).Perm (ringEdges first rest wrap) := by
  obtain ⟨a,t,eq⟩ : ∃ a t, linear first rest=(a,t) := ⟨_,_,rfl⟩
  have spec := linear_spec first rest
  simp only [eq] at spec
  obtain ⟨af,az,cv,ed,single⟩ := spec
  cases wrap with
  | false => simpa [assemble,eq,ringEdges] using And.intro (cv ▸ List.Perm.refl _) ed
  | true =>
    have ne : t≠[] := by
      rintro rfl
      obtain ⟨e,he,no⟩ := breaks.resolve_left (by decide)
      exact Bool.noConfusion (no.symm.trans (single rfl e he))
    obtain ⟨v,e⟩ := close_spec a t ne
    rw [cv] at v; rw [az,af] at e
    simpa [assemble,eq,ringEdges] using And.intro v (e.trans (ed.cons _))

/-- Orient a chosen local path before joining the colors. An inactive port
imposes no condition on its corresponding end. -/
def orient (p : Path Nat) (x y : Nat) (incoming outgoing : Bool) :=
  if (incoming=true → p.first=x) ∧ (outgoing=true → p.last=y) then p else p.reverse

theorem orient_spec (p : Path Nat) (x y : Nat) (incoming outgoing : Bool)
    (left : incoming=true → endpoint x p) (right : outgoing=true → endpoint y p)
    (distinct : incoming=true → outgoing=true → x≠y) :
    let q := orient p x y incoming outgoing
    (incoming=true → q.first=x) ∧ (outgoing=true → q.last=y) ∧
    q.vertices.Perm p.vertices ∧ (pathEdges q).Perm (pathEdges p) := by
  by_cases ok : (incoming=true → p.first=x) ∧ (outgoing=true → p.last=y)
  · exact (by simpa only [orient,if_pos ok] using And.intro ok.1 (And.intro ok.2
        (And.intro (List.Perm.refl p.vertices) (List.Perm.refl (pathEdges p)))))
  · simp only [orient,if_neg ok,reverse_first,reverse_last,reverse_vertices,pathEdges_reverse]
    unfold endpoint at left right
    cases incoming <;> cases outgoing <;> simp_all <;> omega

end OrdinarySquareRingAssembly
#print axioms OrdinarySquareRingAssembly.assemble_spec
#print axioms OrdinarySquareRingAssembly.orient_spec
