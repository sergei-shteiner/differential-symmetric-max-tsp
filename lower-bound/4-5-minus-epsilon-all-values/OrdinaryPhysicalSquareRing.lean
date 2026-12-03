import OrdinarySquarePortObstruction
import OrdinarySquareRingTransitions

/-! A ring of actual normalized exchange squares. Link colors are shared
between adjacent rows; the witnesses include one concrete Hamilton path per
row and color, using all of its internal edge copies. -/
namespace OrdinaryPhysicalSquareRing
open OrdinaryExchangeSquares OrdinarySquarePortObstruction OrdinarySquareRingTransitions PathSplice OrdinaryColors

structure Row where
  profile : Profile
  incoming : V
  outgoing : V
  deriving DecidableEq

def admissible (r : Row) := cap r.profile r.incoming r.outgoing

def rigid (r : Row) := r.profile=7 && ((r.incoming=2 && r.outgoing=3) || (r.incoming=3 && r.outgoing=2))

private theorem rigid_iff (r : Row) : rigid r=true ↔ exceptional r.profile r.incoming r.outgoing := by
  simp [rigid,exceptional]

def switchCount (rows : List Row) := (rows.filter (fun r => !(rigid r))).length

def Realizes (r : Row) (paths : Color → Path Nat) (a b : Color) :=
  partition r.profile (paths 0) (paths 1) (paths 2) ∧ endpoint (paths a) r.incoming.val ∧
  endpoint (paths b) r.outgoing.val ∧ (a=b → r.incoming≠r.outgoing)

inductive Physical : Color → List Row → List Color → List (Color → Path Nat) → Color → Nat → Prop where
  | done (a) : Physical a [] [] [] a 0
  | step {a b z r rs cs fs k} (paths : Color → Path Nat) (localFit : Realizes r paths a b)
      (tail : Physical b rs cs fs z k) :
      Physical a (r::rs) (b::cs) (paths::fs) z (k + (if a=b then 0 else 1))

private def relabel (a b k : Color) : Color := if k=a then 0 else if k=b then 1 else 2

private theorem colors_perm : ∀ a b : Color, a≠b →
    [relabel a b 0,relabel a b 1,relabel a b 2].Perm [0,1,2] := by decide

private def triple (s t u : Path Nat) (k : Color) := if k=0 then s else if k=1 then t else u

private theorem reorder (p : Profile) (colors : Color → Path Nat) (h : partition p (colors 0) (colors 1) (colors 2))
    (a b : Color) (different : a≠b) :
    partition p (colors (relabel a b 0)) (colors (relabel a b 1)) (colors (relabel a b 2)) := by
  obtain ⟨p0,p1,p2,bag⟩ := h
  have pm (k : Color) : (colors k).vertices.Perm OrdinarySquarePortObstruction.cities := by fin_cases k <;> assumption
  have lists := (colors_perm a b different).flatMap_right (fun k => pathEdges (colors k))
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at lists
  refine ⟨pm _,pm _,pm _,?_⟩
  rw [List.append_assoc] at bag ⊢
  exact lists.trans bag

private theorem two_paths (r : Row) (ok : admissible r) (active : rigid r=false) (a b : Color) (ne : a≠b) :
    ∃ paths, Realizes r paths a b := by
  have non : ¬ exceptional r.profile r.incoming r.outgoing := by rw [←rigid_iff,active]; decide
  obtain ⟨s,t,u,h,x,y⟩ := (classification _ _ _ ok).mpr non
  let W := triple s t u
  have part : partition r.profile (W 0) (W 1) (W 2) := h
  refine ⟨fun k => W (relabel a b k),reorder _ _ part a b ne,?_,?_,fun e => False.elim (ne e)⟩
  · simpa [relabel,W,triple] using x
  · simpa [relabel,W,triple,Ne.symm ne] using y

private def pinned : Color → Path Nat := triple (.chain 2 [1,0] 3) (.chain 0 [3,2] 1) (.chain 0 [3,2] 1)

private theorem pinned_part : partition 7 (pinned 0) (pinned 1) (pinned 2) := by unfold partition; decide

private def other (a : Color) : Color := if a=0 then 1 else 0
private theorem distinct : ∀ a : Color, a≠other a := by decide

private theorem one_path (r : Row) (rig : rigid r=true) (a : Color) :
    ∃ paths, Realizes r paths a a := by
  obtain ⟨p,ports⟩ := (rigid_iff r).mp rig
  have part := reorder _ pinned pinned_part a (other a) (distinct a)
  have chosen : pinned (relabel a (other a) a)=.chain 2 [1,0] 3 := by simp [pinned,relabel,triple]
  refine ⟨fun k => pinned (relabel a (other a) k),p ▸ part,?_,?_,?_⟩
  · change endpoint (pinned (relabel a (other a) a)) r.incoming.val
    rcases ports with ⟨x,_⟩|⟨x,_⟩ <;> rw [x,chosen] <;> unfold endpoint <;> decide
  · change endpoint (pinned (relabel a (other a) a)) r.outgoing.val
    rcases ports with ⟨_,y⟩|⟨_,y⟩ <;> rw [y,chosen] <;> unfold endpoint <;> decide
  · intro _; rcases ports with ⟨x,y⟩|⟨x,y⟩ <;> rw [x,y] <;> decide

private theorem switchable (r : Row) (paths : Color → Path Nat) {a b : Color}
    (h : Realizes r paths a b) (ne : a≠b) : rigid r=false := by
  cases value : rigid r with
  | false => rfl
  | true =>
    obtain ⟨p,ports⟩ := (rigid_iff r).mp value
    have h7 : partition 7 (paths 0) (paths 1) (paths 2) := p ▸ h.1
    have left := h.2.1
    have right := h.2.2.1
    rcases ports with ⟨x,y⟩|⟨x,y⟩ <;> rw [x] at left <;> rw [y] at right
    · exact False.elim (ne (forced_same paths h7 a b left right))
    · exact False.elim (ne (forced_same paths h7 b a right left).symm)

private def modes (permissive : Bool) (r : Row) : Modes := ⟨permissive || rigid r,!(rigid r)⟩

private theorem count_modes (b : Bool) (rows : List Row) : changes (rows.map (modes b))=switchCount rows := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    cases h : rigid r <;> simp [changes,switchCount,modes,h,changes,switchCount] at ih ⊢ <;> exact ih

private theorem to_fits {a rows cs fs z k} (run : Physical a rows cs fs z k) :
    Fits a (rows.map (modes true)) cs z k := by
  induction run with
  | done => exact .done _
  | @step a b z r rs cs fs k paths localFit tail ih =>
    by_cases same : a=b
    · subst b
      simpa only [List.map_cons,if_pos rfl,Nat.add_zero] using Fits.stay (r:=modes true r) (by simp [modes]) ih
    · simpa only [List.map_cons,if_neg same] using Fits.turn (r:=modes true r) (by simp [modes,switchable r paths localFit same]) same ih

private theorem of_fits (rows : List Row) (ok : ∀ r∈rows,admissible r) {a cs z k}
    (run : Fits a (rows.map (modes false)) cs z k) : ∃ fs, Physical a rows cs fs z k := by
  induction rows generalizing a cs z k with
  | nil => cases run; exact ⟨[],.done _⟩
  | cons r rs ih =>
    have tailOk := fun s (hs : s∈rs) => ok s (List.mem_cons_of_mem _ hs)
    cases run with
    | stay same tail =>
      obtain ⟨paths,localFit⟩ := one_path r (by simpa [modes] using same) _
      obtain ⟨fs,rest⟩ := ih tailOk tail
      exact ⟨paths::fs,by simpa using Physical.step paths localFit rest⟩
    | turn change different tail =>
      obtain ⟨paths,localFit⟩ := two_paths r (ok r (by simp)) (by simpa [modes] using change) _ _ different
      obtain ⟨fs,rest⟩ := ih tailOk tail
      exact ⟨paths::fs,by simpa [different] using Physical.step paths localFit rest⟩

theorem lengths {a rows cs fs z k} (run : Physical a rows cs fs z k) :
    cs.length=rows.length ∧ fs.length=rows.length := by
  induction run with
  | done => exact ⟨rfl,rfl⟩
  | step _ _ _ ih => simp [ih.1,ih.2]

private theorem termination {a rows cs fs z k} (run : Physical a rows cs fs z k) :
    (cs=[] ∧ a=z ∧ k=0) ∨ z∈cs := by
  induction run with
  | done => exact Or.inl ⟨rfl,rfl,rfl⟩
  | step _ _ _ ih =>
    rcases ih with ⟨_,bz,_⟩|hm
    · exact Or.inr (List.mem_cons.mpr (Or.inl bz.symm))
    · exact Or.inr (List.mem_cons_of_mem _ hm)

private theorem constant {a rows cs fs z k} (run : Physical a rows cs fs z k)
    (one : Color) (initial : a=one) (fixed : ∀ b∈cs,b=one) : k=0 := by
  induction run with
  | done => rfl
  | @step a b z r rs cs fs k paths localFit tail ih =>
    have same := fixed b (List.mem_cons_self ..)
    have count := ih same (fun d hd => fixed d (List.mem_cons_of_mem _ hd))
    simp [count,initial.trans same.symm]

/-- Every color has a missing ring link, so its path segments can be
joined across the remaining runs without closing the entire ring. -/
theorem breaks {a rows cs fs k} (run : Physical a rows cs fs a k) (positive : 0<k)
    (one : Color) : ∃ b∈cs,b≠one := by
  by_contra! fixed
  rcases termination run with ⟨_,_,none⟩|member
  · omega
  · have := constant run one (fixed a member) fixed
    omega

/-- A closed nonmonochromatic port assignment with three actual Hamilton
paths in each square exists exactly when at least two rows are outside
the unique forced-equality case. Consecutive rows use the same color on
their common link. The last row returns to the first link's color. -/
theorem physical_ring_iff (rows : List Row) (ok : ∀ r∈rows,admissible r) :
    (∃ start cs fs k, Physical start rows cs fs start k ∧ 0<k) ↔ 2≤switchCount rows := by
  constructor
  · rintro ⟨a,cs,fs,k,run,positive⟩
    have abstractRun := (ring_iff _).mp ⟨a,cs,k,to_fits run,positive⟩
    rw [count_modes] at abstractRun; exact abstractRun.2
  · intro two
    have live (m : Modes) (hm : m∈rows.map (modes false)) : m.same=true ∨ m.change=true := by
      obtain ⟨r,_,rfl⟩ := List.mem_map.mp hm
      cases h : rigid r <;> simp [modes,h]
    have n : 2≤changes (rows.map (modes false)) := by rwa [count_modes]
    obtain ⟨a,cs,k,run,positive⟩ := (ring_iff _).mpr ⟨live,n⟩
    obtain ⟨fs,real⟩ := of_fits rows ok run
    exact ⟨a,cs,fs,k,real,positive⟩

end OrdinaryPhysicalSquareRing
#print axioms OrdinaryPhysicalSquareRing.breaks
#print axioms OrdinaryPhysicalSquareRing.physical_ring_iff
