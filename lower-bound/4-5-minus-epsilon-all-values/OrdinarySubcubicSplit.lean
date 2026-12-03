import OrdinaryBipartiteColors
import Mathlib.Data.List.Perm.Subperm

/-! A maximal matching followed by one bipartite color class splits any
loopless subcubic multigraph into two classes of degree at most two.
The input names each edge copy separately, including parallel copies. -/
namespace OrdinarySubcubicSplit
open OrdinaryBipartiteColors
set_option linter.unusedSectionVars false
variable {E : Type*} [DecidableEq E]

def touches (L R : E → Nat) (v : Nat) (e : E) := decide (L e=v ∨ R e=v)
def row (L R : E → Nat) (s : List E) (v : Nat) := s.filter (touches L R v)
def covered (L R : E → Nat) (s : List E) (v : Nat) := s.any (touches L R v)

private theorem row_iff {L R : E → Nat} {s : List E} {e : E} {v : Nat} :
    e ∈ row L R s v ↔ e ∈ s ∧ (L e=v ∨ R e=v) := by simp [row,touches]
private theorem covered_iff {L R : E → Nat} {s : List E} {v : Nat} :
    covered L R s v=true ↔ ∃ e ∈ s, L e=v ∨ R e=v := by simp [covered,touches]
private theorem row_nil {L R : E → Nat} {s : List E} {v : Nat} (h : covered L R s v=false) :
    row L R s v=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e he
  exact Bool.noConfusion (h.symm.trans (covered_iff.mpr ⟨e,(row_iff.mp he).1,(row_iff.mp he).2⟩))

def greedy (L R : E → Nat) : List E → List E
  | [] => []
  | e::s =>
    let m := greedy L R s
    if covered L R m (L e) || covered L R m (R e) then m else e::m

private theorem matching (L R : E → Nat) (s : List E) :
    let m := greedy L R s
    m.Sublist s ∧ (∀ v, (row L R m v).length≤1) ∧
    ∀ e∈s, covered L R m (L e) = true ∨ covered L R m (R e) = true := by
  induction s with
  | nil => simp [greedy,row]
  | cons e s ih =>
    let m := greedy L R s
    obtain ⟨sub,one,maxi⟩ := ih
    change (if covered L R m (L e) || covered L R m (R e) then m else e::m).Sublist _ ∧ _
    by_cases h : (covered L R m (L e) || covered L R m (R e))=true
    · simp only [greedy,show greedy L R s=m from rfl, h,if_true]
      exact ⟨sub.cons e,one,fun f hf => (List.mem_cons.mp hf).elim
        (fun eq => eq ▸ Bool.or_eq_true_iff.mp h) (maxi f)⟩
    · have off : covered L R m (L e)=false ∧ covered L R m (R e)=false := by simpa using h
      simp only [greedy,show greedy L R s=m from rfl, h,if_false]
      refine ⟨sub.cons₂ e,?_,?_⟩
      · intro v
        by_cases atV : L e=v ∨ R e=v
        · have empty : covered L R m v=false := atV.elim (fun h => h ▸ off.1) (fun h => h ▸ off.2)
          simpa [row,List.filter_cons,touches,atV] using congrArg List.length (row_nil empty) |>.le
        · simpa [row,List.filter_cons,touches,atV] using one v
      · intro f hf
        have lift {x} (hit : covered L R m x=true) : covered L R (e::m) x=true := by simp [covered,hit] at *; simp_all
        obtain rfl|hs := List.mem_cons.mp hf
        · exact .inl (covered_iff.mpr ⟨f,by simp,.inl rfl⟩)
        · exact (maxi f hs).imp lift lift

def cross (L R : E → Nat) (m s : List E) :=
  s.filter (fun e => covered L R m (L e) != covered L R m (R e))
def left (L R : E → Nat) (m : List E) (e : E) :=
  if covered L R m (L e) then R e else L e
def right (L R : E → Nat) (m : List E) (e : E) :=
  if covered L R m (L e) then L e else R e

private theorem sides {L R : E → Nat} {m s : List E} {e} (he : e ∈ cross L R m s) :
    covered L R m (left L R m e)=false ∧ covered L R m (right L R m e)=true := by
  have eq := (List.mem_filter.mp he).2
  cases a : covered L R m (L e) <;> cases b : covered L R m (R e) <;> simp_all [left,right]

private theorem at_sides (L R : E → Nat) (m : List E) (e : E) (v : Nat) :
    (left L R m e=v ∨ right L R m e=v) ↔ L e=v ∨ R e=v := by
  simp only [left,right]; split <;> tauto

private theorem unique_length {l : List E} (nd : l.Nodup)
    (unique : ∀ e∈l, ∀ f∈l, e=f) : l.length≤1 := by
  cases l with
  | nil => simp
  | cons e es =>
    cases es with
    | nil => simp
    | cons f fs =>
      have same := unique e (by simp) f (by simp)
      exact ((List.nodup_cons.mp nd).1 (by simp [same])).elim

private theorem cross_color_matching (L R : E → Nat) (m s x : List E)
    (sub : x ⊆ cross L R m s) (nd : x.Nodup) (p : E → Fin 3)
    (pr : Proper (left L R m) (right L R m) x p) (v : Nat) :
    (row L R (x.filter (fun e => p e == 0)) v).length≤1 := by
  apply unique_length ((nd.filter _).filter _)
  intro e he f hf
  obtain ⟨es,ep⟩ := row_iff.mp he
  obtain ⟨fs,fp⟩ := row_iff.mp hf
  obtain ⟨ex,ec⟩ := List.mem_filter.mp es
  obtain ⟨fx,fc⟩ := List.mem_filter.mp fs
  apply Classical.byContradiction
  intro ne
  apply pr e ex f fx ne _ ((beq_iff_eq.mp ec).trans (beq_iff_eq.mp fc).symm)
  rcases (at_sides L R m e v).mpr ep with el|er <;> rcases (at_sides L R m f v).mpr fp with fl|fr
  · exact .inl (el.trans fl.symm)
  · have a := (sides (sub ex)).1; have b := (sides (sub fx)).2; rw [el] at a; rw [fr] at b; simp_all
  · have a := (sides (sub ex)).2; have b := (sides (sub fx)).1; rw [er] at a; rw [fl] at b; simp_all
  · exact .inr (er.trans fr.symm)

/-- Retain at most the first two edges at each left endpoint. -/
def takeTwo (l : E → Nat) (s : List E) :=
  s.filter (fun e => decide (e∈(s.filter (fun f => l f == l e)).take 2))

private theorem trim_row (l : E → Nat) (s : List E) (nd : s.Nodup) (v : Nat) :
    ((takeTwo l s).filter (fun e => l e == v)).Perm ((s.filter (fun f => l f == v)).take 2) := by
  apply (List.perm_ext_iff_of_nodup ((nd.filter _).filter _) ((nd.filter _).sublist (List.take_sublist ..))).2
  intro e
  constructor
  · intro h
    obtain ⟨trim,hit⟩ := List.mem_filter.mp h
    have old := of_decide_eq_true (List.mem_filter.mp trim).2
    simpa [beq_iff_eq.mp hit] using old
  · intro he
    have h := (List.take_sublist ..).subset he
    obtain ⟨orig,atV⟩ := List.mem_filter.mp h
    exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨orig,by simpa [beq_iff_eq.mp atV] using he⟩,atV⟩

private theorem right_room (L R : E → Nat) (g : List E) (nd : g.Nodup)
    (cap : ∀ v, (row L R g v).length≤3) (v : Nat) :
    let a := greedy L R g
    ((cross L R a g).filter (fun e => right L R a e == v)).length≤2 := by
  let a := greedy L R g
  let z := (cross L R a g).filter (fun e => right L R a e == v)
  have simple : z.Nodup := (nd.filter _).filter _
  have sub : z ⊆ row L R g v := by
    intro e he
    obtain ⟨hc,atV⟩ := List.mem_filter.mp he
    exact row_iff.mpr ⟨(List.mem_filter.mp hc).1,(at_sides L R a e v).mp (.inr (beq_iff_eq.mp atV))⟩
  by_cases empty : z=[]
  · change z.length≤2; simp [empty]
  obtain ⟨f,hf⟩ := List.exists_mem_of_ne_nil z empty
  obtain ⟨fc,fr⟩ := List.mem_filter.mp hf
  have yes := (sides fc).2
  rw [beq_iff_eq.mp fr] at yes
  obtain ⟨e,ea,ev⟩ := covered_iff.mp yes
  have no : e∉z := by
    intro he
    have ex := (List.mem_filter.mp (List.mem_filter.mp he).1).2
    have h1 : covered L R a (L e)=true := covered_iff.mpr ⟨e,ea,.inl rfl⟩
    have h2 : covered L R a (R e)=true := covered_iff.mpr ⟨e,ea,.inr rfl⟩
    change (covered L R a (L e) != covered L R a (R e))=true at ex
    simp [h1,h2] at ex
  have eg := (matching L R g).1.subset ea
  have sub2 : e::z ⊆ row L R g v := by
    intro i hi; exact (List.mem_cons.mp hi).elim (fun h => h ▸ row_iff.mpr ⟨eg,ev⟩) (fun h => sub h)
  have small := (List.subperm_of_subset (List.nodup_cons.mpr ⟨no,simple⟩) sub2).length_le.trans (cap v)
  change z.length≤2; simp only [List.length_cons] at small; omega

private theorem free_row (L R : E → Nat) (g : List E) (v : Nat)
    (off : covered L R (greedy L R g) v=false) :
    let a := greedy L R g
    let x := cross L R a g
    x.filter (fun e => left L R a e == v) = row L R g v := by
  let a := greedy L R g
  have test (e : E) (he : e∈g) :
      ((covered L R a (L e) != covered L R a (R e)) && (left L R a e == v)) = touches L R v e := by
    have mx := (matching L R g).2.2 e he
    change covered L R a (L e)=true ∨ covered L R a (R e)=true at mx
    change covered L R a v=false at off
    by_cases h : L e=v <;> by_cases k : R e=v <;> cases u : covered L R a (L e) <;>
      cases w : covered L R a (R e) <;> simp_all [left,touches]
  simp only [cross,row,List.filter_filter]
  apply List.filter_congr; intro e he
  simpa only [Bool.and_comm, a] using test e he

/-- Select the first matching on unreserved edges, a second matching
on the trimmed bipartite graph, and leave all reserved edges in the remainder. -/
def splitAvoid (L R : E → Nat) (reserve : E → Bool) (s : List E) : List E × List E × List E :=
  let g := s.filter (fun e => !reserve e)
  let a := greedy L R g
  let x := takeTwo (left L R a) (cross L R a g)
  let p := color (left L R a) (right L R a) x
  let t := x.filter (fun e => p e == 0)
  (a,t,s.filter (fun e => decide (e∉a ∧ e∉t)))

theorem avoid_spec (L R : E → Nat) (reserve : E → Bool) (s : List E) (nd : s.Nodup)
    (cap : ∀ v, (row L R s v).length≤3) (reserved : ∀ v, (row L R (s.filter reserve) v).length≤1) :
    let (a,t,b) := splitAvoid L R reserve s
    (a++t++b).Perm s ∧ (∀ e∈a++t, reserve e=false) ∧ (∀ v, (row L R a v).length≤1) ∧
      (∀ v, (row L R t v).length≤1) ∧ ∀ v, (row L R b v).length≤2 := by
  let g := s.filter (fun e => !reserve e)
  let a := greedy L R g
  let y := cross L R a g
  let l := left L R a; let r := right L R a
  let x := takeTwo l y
  let p := color l r x
  let t := x.filter (fun e => p e == 0)
  let b := s.filter (fun e => decide (e∉a ∧ e∉t))
  have gnd : g.Nodup := nd.filter _
  have asub : a.Sublist g := (matching L R g).1
  have ysub : y.Sublist g := List.filter_sublist _
  have xsub : x.Sublist y := List.filter_sublist _
  have ts : t.Sublist x := List.filter_sublist _
  have tg := (ts.trans xsub).trans ysub
  have xnd := xsub.nodup (ysub.nodup gnd)
  have gcap (v) : (row L R g v).length≤3 := ((List.filter_sublist s).filter _).length_le.trans (cap v)
  have lc (v) : (x.filter (fun e => l e == v)).length ≤ 2 := by
    have eq := (trim_row l y (ysub.nodup gnd) v).length_eq
    change (x.filter (fun e => l e == v)).length = _ at eq
    rw [eq,List.length_take]; exact Nat.min_le_left ..
  have rc (v) : (x.filter (fun e => r e == v)).length ≤ 2 :=
    (xsub.filter _).length_le.trans (right_room L R g gnd gcap v)
  have pr := color_spec l r x xnd (fun v => (lc v).trans (by decide)) (fun v => (rc v).trans (by decide))
  have two := first_two_colors l r x lc rc
  have am := (matching L R g).2.1
  have tm := cross_color_matching L R a g x xsub.subset xnd p pr
  have off (e : E) (h : e∈a++t) : reserve e=false := by
    have hg : e∈g := (List.mem_append.mp h).elim (fun he => asub.subset he) (fun he => tg.subset he)
    simpa using (List.mem_filter.mp hg).2
  have dis : List.Disjoint a t := by
    intro e ea et
    have xx := (List.mem_filter.mp (xsub.subset (ts.subset et))).2
    have h1 : covered L R a (L e)=true := covered_iff.mpr ⟨e,ea,.inl rfl⟩
    have h2 : covered L R a (R e)=true := covered_iff.mpr ⟨e,ea,.inr rfl⟩
    change (covered L R a (L e) != covered L R a (R e))=true at xx
    simp [h1,h2] at xx
  have atN := (asub.nodup gnd).append (tg.nodup gnd) dis
  have disB : List.Disjoint (a++t) b := by
    intro e he hb
    have miss := of_decide_eq_true (List.mem_filter.mp hb).2
    exact (List.mem_append.mp he).elim miss.1 miss.2
  have part : (a++t++b).Perm s := by
    apply (List.perm_ext_iff_of_nodup (atN.append (nd.filter _) disB) nd).2
    intro e
    have as : e∈a → e∈s := fun he => (List.mem_filter.mp (asub.subset he)).1
    have st : e∈t → e∈s := fun he => (List.mem_filter.mp (tg.subset he)).1
    simp only [b,List.mem_append,List.mem_filter,decide_eq_true_eq]; tauto
  refine ⟨part,off,am,tm,?_⟩
  intro v
  change (row L R b v).length≤2
  have eq := (part.filter (touches L R v)).length_eq
  simp only [List.filter_append,List.length_append] at eq
  change (row L R a v).length + (row L R t v).length + (row L R b v).length = (row L R s v).length at eq
  by_contra! large
  have capV := cap v
  have full : (row L R s v).length=3 := by omega
  have az : (row L R a v).length=0 := by omega
  have tz : (row L R t v).length=0 := by omega
  have miss : covered L R a v=false := by
    cases yes : covered L R a v with
    | false => rfl
    | true =>
      obtain ⟨e,he,ev⟩ := covered_iff.mp yes
      have positive := List.length_pos_of_mem (row_iff.mpr ⟨he,ev⟩)
      change 0<(row L R a v).length at positive; omega
  have cnt := ((List.filter_append_perm reserve s).filter (touches L R v)).length_eq
  simp only [List.filter_append,List.length_append] at cnt
  change (row L R (s.filter reserve) v).length + (row L R g v).length = (row L R s v).length at cnt
  have leftFull := (trim_row l y (ysub.nodup gnd) v).length_eq
  rw [List.length_take] at leftFull
  have frow := free_row L R g v miss
  change y.filter (fun e => l e == v) = row L R g v at frow
  rw [frow] at leftFull
  have res := reserved v
  let z := x.filter (fun e => l e == v)
  have len : z.length=2 := by change z.length = _ at leftFull; omega
  have seen (e : E) (hz : e∈z) : p e=1 := by
    obtain ⟨ex,atV⟩ := List.mem_filter.mp hz
    have non2 := two e ex
    change p e≠2 at non2
    have non0 : p e≠0 := by
      intro zero
      have et : e∈t := List.mem_filter.mpr ⟨ex,beq_iff_eq.mpr zero⟩
      have ev := (at_sides L R a e v).mp (.inl (beq_iff_eq.mp atV))
      have pos := List.length_pos_of_mem (row_iff.mpr ⟨et,ev⟩)
      change 0<(row L R t v).length at pos
      omega
    exact (by decide : ∀ c : Fin 3, c≠2 → c≠0 → c=1) (p e) non2 non0
  have short : z.length≤1 := by
    apply unique_length (xnd.filter _)
    intro e he f hf
    by_contra ne
    obtain ⟨ex,ev⟩ := List.mem_filter.mp he
    obtain ⟨fx,fv⟩ := List.mem_filter.mp hf
    exact pr e ex f fx ne (.inl ((beq_iff_eq.mp ev).trans (beq_iff_eq.mp fv).symm)) ((seen e he).trans (seen f hf).symm)
  omega

/-- The unrestricted split is obtained by reserving no edges. -/
def split (L R : E → Nat) (s : List E) := splitAvoid L R (fun _ => false) s

theorem split_spec (L R : E → Nat) (s : List E) (nd : s.Nodup)
    (cap : ∀ v, (row L R s v).length≤3) :
    let (a,t,b) := split L R s
    (a++t++b).Perm s ∧ (∀ v, (row L R a v).length≤1) ∧ (∀ v, (row L R t v).length≤1) ∧
      ∀ v, (row L R b v).length≤2 := by
  obtain ⟨part,_,a,t,b⟩ := avoid_spec L R (fun _ => false) s nd cap (by simp [row])
  exact ⟨part,a,t,b⟩

/-- Each matching copy gets a different supplemental matching. Parallel
copies in the input may use distinct edge IDs for this unrestricted version. -/
def five (L R : E → Nat) (c m s : List E) : List (List E) :=
  let (q,t,b) := split L R s
  [c,c,m++q,m++t,b]

private theorem five_partition (c m a t b s : List E) (part : (a++t++b).Perm s) :
    ([c,c,m++a,m++t,b] : List (List E)).flatten.Perm (c++c++m++m++s) := by
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc] at part ⊢
  apply List.Perm.append_left; apply List.Perm.append_left; apply List.Perm.append_left
  simpa only [List.append_assoc] using ((List.perm_append_comm (l₁:=a) (l₂:=m)).append_right (t++b) |>.trans
    (by simpa [List.append_assoc] using part.append_left m))

theorem five_spec (L R : E → Nat) (c m s : List E) (nd : s.Nodup)
    (cover : ∀ v, (row L R c v).length≤2) (matchCap : ∀ v, (row L R m v).length≤1)
    (cap : ∀ v, (row L R s v).length≤3) :
    (five L R c m s).length=5 ∧ (five L R c m s).flatten.Perm (c++c++m++m++s) ∧
      ∀ k∈five L R c m s, ∀ v, (row L R k v).length≤2 := by
  obtain ⟨a,t,b,parts⟩ : ∃ a t b,split L R s=(a,t,b) := ⟨_,_,_,rfl⟩
  have h := split_spec L R s nd cap
  rw [parts] at h
  obtain ⟨part,ma,mt,mb⟩ := h
  have eq : five L R c m s=[c,c,m++a,m++t,b] := by simp only [five,parts]
  rw [eq]
  refine ⟨rfl,five_partition _ _ _ _ _ _ part,?_⟩
  intro k hk v
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  obtain rfl|rfl|rfl|rfl|rfl := hk
  · exact cover v
  · exact cover v
  · simpa only [row,List.filter_append,List.length_append] using Nat.add_le_add (matchCap v) (ma v)
  · simpa only [row,List.filter_append,List.length_append] using Nat.add_le_add (matchCap v) (mt v)
  · exact mb v

/-- On simple input lists, reserve every edge of the original perfect
matching for the last class. This eliminates parallel copies within all
five classes when the edge labels are normalized unordered city pairs. -/
def fiveSimple (L R : E → Nat) (c m s : List E) : List (List E) :=
  let (q,t,b) := splitAvoid L R (fun e => decide (e∈m)) s
  [c,c,m++q,m++t,b]

theorem five_simple_spec (L R : E → Nat) (c m s : List E)
    (cd : c.Nodup) (md : m.Nodup) (sd : s.Nodup)
    (cover : ∀ v, (row L R c v).length≤2) (matchCap : ∀ v, (row L R m v).length≤1)
    (cap : ∀ v, (row L R s v).length≤3) :
    (fiveSimple L R c m s).length=5 ∧ (fiveSimple L R c m s).flatten.Perm (c++c++m++m++s) ∧
      ∀ k∈fiveSimple L R c m s, k.Nodup ∧ ∀ v, (row L R k v).length≤2 := by
  let reserve := fun e => decide (e∈m)
  have oldCap (v) : (row L R (s.filter reserve) v).length≤1 := by
    have nd : (row L R (s.filter reserve) v).Nodup := (sd.filter _).filter _
    have sub : row L R (s.filter reserve) v ⊆ row L R m v := by
      intro e he
      obtain ⟨sel,touch⟩ := row_iff.mp he
      exact row_iff.mpr ⟨of_decide_eq_true (List.mem_filter.mp sel).2,touch⟩
    exact (List.subperm_of_subset nd sub).length_le.trans (matchCap v)
  obtain ⟨a,t,b,parts⟩ : ∃ a t b,splitAvoid L R reserve s=(a,t,b) := ⟨_,_,_,rfl⟩
  have h := avoid_spec L R reserve s sd cap oldCap
  rw [parts] at h
  obtain ⟨part,off,ma,mt,mb⟩ := h
  have eq : fiveSimple L R c m s=[c,c,m++a,m++t,b] := by
    change (match splitAvoid L R reserve s with | (a,t,b) => [c,c,m++a,m++t,b])=_
    rw [parts]
  rw [eq]
  have no := part.nodup_iff.mpr sd
  obtain ⟨atND,bnd,_⟩ := List.nodup_append.mp no
  obtain ⟨and',tnd,_⟩ := List.nodup_append.mp atND
  have disA : List.Disjoint m a := by
    intro e em ea; have x := off e (List.mem_append_left _ ea)
    simp [reserve,em] at x
  have disT : List.Disjoint m t := by
    intro e em et; have x := off e (List.mem_append_right _ et)
    simp [reserve,em] at x
  refine ⟨rfl,five_partition _ _ _ _ _ _ part,?_⟩
  · intro k hk
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    obtain rfl|rfl|rfl|rfl|rfl := hk
    · exact ⟨cd,cover⟩
    · exact ⟨cd,cover⟩
    · exact ⟨md.append and' disA,fun v => by simpa only [row,List.filter_append,List.length_append] using Nat.add_le_add (matchCap v) (ma v)⟩
    · exact ⟨md.append tnd disT,fun v => by simpa only [row,List.filter_append,List.length_append] using Nat.add_le_add (matchCap v) (mt v)⟩
    · exact ⟨bnd,mb⟩

end OrdinarySubcubicSplit
#print axioms OrdinarySubcubicSplit.split_spec
#print axioms OrdinarySubcubicSplit.five_spec

#print axioms OrdinarySubcubicSplit.avoid_spec

#print axioms OrdinarySubcubicSplit.five_simple_spec
