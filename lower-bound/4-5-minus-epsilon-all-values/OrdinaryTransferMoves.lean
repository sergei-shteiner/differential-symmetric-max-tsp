import OrdinaryTwoColors
import Mathlib.Data.List.FinRange

/-! A weaker replacement for the two legal transfers per cycle in the
Hassin–Rubinstein algorithm. Five batches suffice using only one local
splice lemma. Each batch of centres has disjoint three-city neighborhoods.
The algorithm can splice at every centre of a batch, and exposes each
centre in the residual cycle. -/
namespace OrdinaryTransferMoves
open OrdinaryColors OrdinaryTwoColors PathSplice

structure Triple where
  city : Nat
  left : Nat
  right : Nat
  deriving DecidableEq

def Triple.nodes (t : Triple) := [t.city,t.left,t.right]

structure Move where
  out : Forest
  links : List Edge

def run (f : Forest) : List Triple → Option Move
  | [] => some ⟨f,[]⟩
  | t::ts => do
    let (b,g) ← chooseJoin t.city t.left t.right f
    let m ← run g ts
    return ⟨m.out,(t.city,if b then t.left else t.right)::m.links⟩

structure Installs (f : Forest) (ts : List Triple) (m : Move) : Prop where
  cities_perm : (cities m.out).Perm (cities f)
  edges_perm : (classEdges m.out).Perm (m.links.map (fun d => edge d.1 d.2) ++ classEdges f)
  centers : m.links.map Prod.fst = ts.map Triple.city
  legal : ∀d∈m.links,∃t∈ts,d.1=t.city ∧ (d.2=t.left ∨ d.2=t.right)
  ports : (endpoints m.links).Nodup
  preserve : ∀v,v∉endpoints m.links → available f v → available m.out v

private theorem touched {f ts m} (h : Installs f ts m) {v} (hit : v∈endpoints m.links) :
    v∈ts.flatMap Triple.nodes := by
  obtain ⟨d,hd,w⟩ := List.mem_flatMap.mp hit
  obtain ⟨t,ht,h₁,h₂⟩ := h.legal d hd
  apply List.mem_flatMap.mpr; refine ⟨t,ht,?_⟩
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at w
  simp only [Triple.nodes,List.mem_cons,List.mem_nil_iff,or_false]
  rcases w with rfl|rfl
  · exact Or.inl h₁
  · exact Or.inr h₂

theorem run_spec (f : Forest) (ts : List Triple) (fresh : (ts.flatMap Triple.nodes).Nodup)
    (avail : ∀v∈ts.flatMap Triple.nodes,available f v) :
    ∃m,run f ts=some m ∧ Installs f ts m := by
  induction ts generalizing f with
  | nil => exact ⟨⟨f,[]⟩,rfl,.mk (.refl _) (.refl _) rfl (by simp) (by simp [endpoints]) (by simp)⟩
  | cons t ts ih =>
    have nd : (t.city::t.left::t.right::ts.flatMap Triple.nodes).Nodup := fresh
    obtain ⟨hc,hl,hr,tail⟩ := (show t.city∉t.left::t.right::ts.flatMap Triple.nodes ∧
      t.left∉t.right::ts.flatMap Triple.nodes ∧ t.right∉ts.flatMap Triple.nodes ∧ (ts.flatMap Triple.nodes).Nodup from by simpa only [List.nodup_cons] using nd)
    simp only [List.mem_cons,not_or] at hc hl
    have all (v) (h : v=t.city ∨ v=t.left ∨ v=t.right ∨ v∈ts.flatMap Triple.nodes) : available f v :=
      avail v (by simpa [Triple.nodes] using h)
    obtain ⟨b,g,take,cg,eg,pg⟩ := join_progress t.city t.left t.right f hc.1 hc.2.1 hl.1
      (all _ (.inl rfl)) (all _ (.inr (.inl rfl))) (all _ (.inr (.inr (.inl rfl))))
    let other:=if b then t.left else t.right
    have notOther : other∉ts.flatMap Triple.nodes := by cases b <;> simp_all [other]
    have diff : t.city≠other := by cases b <;> simp_all [other]
    obtain ⟨m,next,h⟩ := ih g tail (fun v hv => pg v (fun eq => hc.2.2 (eq ▸ hv))
      (fun (eq : v=other) => notOther (eq ▸ hv)) (all v (.inr (.inr (.inr hv)))))
    refine ⟨⟨m.out,(t.city,other)::m.links⟩,by simp [run,take,next,other],?_⟩
    constructor
    · exact h.cities_perm.trans cg
    · have perm := h.edges_perm.trans ((List.Perm.refl _).append eg)
      have mid := perm.trans List.perm_middle
      cases b <;> simpa [other] using mid
    · simp [h.centers]
    · intro d hd
      rcases List.mem_cons.mp hd with rfl|q
      · exact ⟨t,.head _,rfl,by cases b <;> simp [other]⟩
      · obtain ⟨u,hu,rest⟩ := h.legal _ q; exact ⟨u,.tail _ hu,rest⟩
    · change (t.city::other::endpoints m.links).Nodup
      exact List.nodup_cons.mpr ⟨by simp [diff,show t.city∉endpoints m.links from fun q => hc.2.2 (touched h q)],
        List.nodup_cons.mpr ⟨fun q => notOther (touched h q),h.ports⟩⟩
    · intro v unused free
      change v∉t.city::other::endpoints m.links at unused
      simp only [List.mem_cons,not_or] at unused
      exact h.preserve v unused.2.2 (pg v unused.1 unused.2.1 free)

variable {k : Nat}

def before (j : Fin k) : Fin k := ⟨if j.val=0 then k-1 else j.val-1,by split <;> omega⟩
def after (j : Fin k) : Fin k := ⟨if j.val+1=k then 0 else j.val+1,by split <;> omega⟩

def group (j : Fin k) : Fin 5 :=
  ⟨if j.val=0 then 3 else if j.val+1=k then 4 else j.val%3,by split_ifs <;> omega⟩

def triple (city : Fin k → Nat) (j : Fin k) : Triple := ⟨city j,city (before j),city (after j)⟩

def ids (i : Fin 5) : List (Fin k) := (List.finRange k).filter (fun j => decide (group j=i))

private theorem indices (j : Fin k) (size : 3≤k) :
    j≠before j ∧ j≠after j ∧ before j≠after j := by
  have bad (a b : Fin k) (ne : a.val≠b.val) : a≠b := fun eq => ne (congrArg Fin.val eq)
  refine ⟨bad _ _ ?_,bad _ _ ?_,bad _ _ ?_⟩ <;> simp only [before,after] <;> split_ifs <;> omega

private theorem far (j l : Fin k) (c : group j=group l) (ne : j≠l) :
    ∀a∈[j,before j,after j],∀b∈[l,before l,after l],a≠b := by
  have distinct : j.val≠l.val := fun h => ne (Fin.ext h)
  have eq := congrArg Fin.val c
  change (if j.val=0 then 3 else if j.val+1=k then 4 else j.val%3)=(if l.val=0 then 3 else if l.val+1=k then 4 else l.val%3) at eq
  split_ifs at eq <;> try omega
  intro a ha b hb hit
  have val := congrArg Fin.val hit
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at ha hb
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
    (try simp only [before,after] at val) <;> (try split_ifs at val) <;> omega

private theorem batch_nodup (city : Fin k → Nat) (i : Fin 5) (simple : Function.Injective city)
    (size : 3≤k) : (((ids (k:=k) i).map (triple city)).flatMap Triple.nodes).Nodup := by
  rw [List.flatMap_map]
  apply List.nodup_flatMap.mpr
  constructor
  · intro j _
    obtain ⟨a,b,c⟩ := indices j size
    simp [Function.comp_def,triple,Triple.nodes,simple.ne a,simple.ne b,simple.ne c]
  · apply ((List.nodup_finRange k).filter _).imp_of_mem
    intro j l hj hl ne
    have same := (of_decide_eq_true (List.mem_filter.mp hj).2).trans (of_decide_eq_true (List.mem_filter.mp hl).2).symm
    exact List.disjoint_left.mpr (fun x hx hy => by
      have sub (j) (h : x∈(Triple.nodes ∘ triple city) j) : ∃a∈[j,before j,after j],city a=x := by
        change x∈[city j,city (before j),city (after j)] at h
        rcases (by simpa using h : x=city j ∨ x=city (before j) ∨ x=city (after j)) with h|h|h
        · exact ⟨_,.head _,h.symm⟩
        · exact ⟨_,.tail _ (.head _),h.symm⟩
        · exact ⟨_,.tail _ (.tail _ (.head _)),h.symm⟩
      obtain ⟨a,ma,eq⟩ := sub _ hx; obtain ⟨b,mb,eq'⟩ := sub _ hy
      exact far j l same ne a ma b mb (simple (eq.trans eq'.symm)))

/-- If one of the five batches is empty, choose a single centre. Every
move then opens the cycle. `group j` is always a batch containing `j`. -/
def batch (size : 3≤k) (i : Fin 5) : List (Fin k) :=
  if (ids (k:=k) i).isEmpty then [⟨0,by omega⟩] else ids i

theorem offered (size : 3≤k) (j : Fin k) : j∈batch size (group j) := by
  have h : j∈ids (group j) := List.mem_filter.mpr ⟨List.mem_finRange _,by simp⟩
  have ne : ids (k:=k) (group j)≠[] := by intro nil; simp [nil] at h
  simp [batch,List.isEmpty_iff,ne,h]

theorem nonempty (size : 3≤k) (i : Fin 5) : batch size i≠[] := by
  unfold batch; split <;> simp_all

theorem local_move (f : Forest) (city : Fin k → Nat) (size : 3≤k) (simple : Function.Injective city)
    (avail : ∀j,available f (city j)) (i : Fin 5) :
    ∃m,run f ((batch size i).map (triple city))=some m ∧ Installs f ((batch size i).map (triple city)) m := by
  apply run_spec
  · unfold batch; split
    · obtain ⟨a,b,c⟩ := indices (⟨0,by omega⟩ : Fin k) size
      simp [triple,Triple.nodes,simple.ne a,simple.ne b,simple.ne c]
    · exact batch_nodup city i simple size
  · intro v hv
    obtain ⟨t,ht,hv⟩ := List.mem_flatMap.mp hv
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
    simp only [triple,Triple.nodes,List.mem_cons,List.mem_nil_iff,or_false] at hv
    rcases hv with rfl|rfl|rfl <;> exact avail _

end OrdinaryTransferMoves
#print axioms OrdinaryTransferMoves.local_move
#print axioms OrdinaryTransferMoves.offered
#print axioms OrdinaryTransferMoves.nonempty
