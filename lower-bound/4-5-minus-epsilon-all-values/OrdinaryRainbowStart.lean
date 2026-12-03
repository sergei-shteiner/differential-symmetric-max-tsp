import OrdinaryRainbowComponents
import OrdinaryRainbowNetworkInput

/-! The component merger recovers an actual bipartition from its mere
existence, including inputs with even cycles and parallel links. The witness
labelling and the component offsets occur only in the proof. -/
namespace OrdinaryRainbowStart
open OrdinaryRainbowCut OrdinaryRainbowComponents OrdinaryRainbowNetworkInput OrdinaryColors
variable {C E : Type*} [DecidableEq C]

private def Fits (s : State C) (w : C → Bool) :=
  ∃ offset : C → Bool, ∀ i, w i = xor (s.side i) (offset (s.root i))

private theorem compatible : ∀ (x p q a b : Bool), xor p a ≠ xor q b →
    xor x a = xor (if p == q then !x else x) b := by decide

private theorem merge_fits (G : Network C E) (e : E) (s : State C) (w : C → Bool)
    (old : Fits s w) (proper : w (G.left e) ≠ w (G.right e)) : Fits (merge G e s) w := by
  obtain ⟨off,applyOff⟩ := old
  by_cases same : s.root (G.left e)=s.root (G.right e)
  · simpa [merge,same] using (show Fits s w from ⟨off,applyOff⟩)
  · refine ⟨off,fun i => ?_⟩
    rw [applyOff,applyOff] at proper
    rw [applyOff i]
    by_cases inside : s.root i = s.root (G.left e)
    · simpa [merge,same,inside] using compatible (s.side i) _ _ _ _ proper
    · simp [merge,same,inside]

private theorem paint_fits (G : Network C E) (es : List E) (w : C → Bool)
    (proper : ∀ e∈es, w (G.left e) ≠ w (G.right e)) : Fits (paint G es) w := by
  induction es with
  | nil => exact ⟨w,fun i => by simp [paint]⟩
  | cons e es ih => exact merge_fits G e _ w (ih (fun f hf => proper f (List.mem_cons_of_mem _ hf))) (proper e (by simp))

private theorem grouped (G : Network C E) (es : List E) :
    ∀ e∈es, (paint G es).root (G.left e) = (paint G es).root (G.right e) := by
  induction es with
  | nil => simp
  | cons e es ih =>
    intro f hf
    let t := paint G es
    change (merge G e t).root (G.left f) = (merge G e t).root (G.right f)
    rcases List.mem_cons.mp hf with rfl|old
    · by_cases eq : t.root (G.left f)=t.root (G.right f) <;> simp [merge,eq,Ne.symm]
    · have h : t.root (G.left f) = t.root (G.right f) := ih f old
      by_cases eq : t.root (G.left e)=t.root (G.right e) <;> simp [merge,eq,h]

/-- Restores any promised two-colouring using only the link list. The scan
uses the same `paint` as the Eulerian-obstruction theorem. -/
theorem recover (G : Network C E) (es : List E)
    (existsSide : ∃ w : C → Bool, ∀ e∈es, w (G.left e) ≠ w (G.right e)) :
    ∀ e∈es, (paint G es).side (G.left e) ≠ (paint G es).side (G.right e) := by
  obtain ⟨w,proper⟩ := existsSide
  obtain ⟨off,corr⟩ := paint_fits G es w proper
  intro e he same
  apply proper e he
  rw [corr,corr,same,grouped G es e he]

/-- Constraints only arise on links between different frozen rows. A
matching chord remains local even when its row is frozen. -/
def links {cs : List (List Nat)} {m : List Edge} (pm : (endpoints m).Perm cs.flatten) (fixed : Row cs → Bool) :=
  (List.finRange m.length).filter (fun e => decide (left pm e≠right pm e) && fixed (left pm e) && fixed (right pm e))

def startFor {cs : List (List Nat)} {m : List Edge} (pm : (endpoints m).Perm cs.flatten) (fixed : Row cs → Bool) :=
  (paint (network pm) (links pm fixed)).side

def CitySides (cs : List (List Nat)) (m : List Edge) (fixed s : Row cs → Bool) :=
  ∀ (i j : Row cs) (e : ID m), i≠j → fixed i=true → fixed j=true →
    (m.get e).1∈cs.get i → (m.get e).2∈cs.get j → s i≠s j

private theorem rows {cs : List (List Nat)} {m : List Edge} (pm : (endpoints m).Perm cs.flatten)
    (e : ID m) : (m.get e).1∈cs.get (left pm e) ∧ (m.get e).2∈cs.get (right pm e) :=
  ⟨owner_mem _ _ _,owner_mem _ _ _⟩

theorem startFor_proper {cs : List (List Nat)} {m : List Edge} (ns : cs.flatten.Nodup)
    (pm : (endpoints m).Perm cs.flatten) (fixed : Row cs → Bool) (promise : ∃ w, CitySides cs m fixed w) :
    CitySides cs m fixed (startFor pm fixed) := by
  obtain ⟨w,proper⟩ := promise
  have good := recover (network pm) (links pm fixed) ⟨w,by
    intro e he
    obtain ⟨⟨diff,hl⟩,hr⟩ := (by simpa [links] using he : (left pm e≠right pm e ∧ fixed (left pm e)=true) ∧ fixed (right pm e)=true)
    exact proper _ _ e diff hl hr (rows pm e).1 (rows pm e).2⟩
  intro i j e diff fi fj hi hj
  have eqL : left pm e = i := (owner_iff cs ns _ _ i).mpr hi
  have eqR : right pm e = j := (owner_iff cs ns _ _ j).mpr hj
  have mem : e∈links pm fixed := by simp [links,eqL,eqR,diff,fi,fj]
  have := good e mem
  change startFor pm fixed (left pm e) ≠ startFor pm fixed (right pm e) at this
  simpa only [eqL,eqR] using this

/-- Computed labels for triangles and squares together. -/
def start {cs : List (List Nat)} {m : List Edge} (pm : (endpoints m).Perm cs.flatten) := startFor pm (shortRow cs)

theorem start_proper {cs : List (List Nat)} {m : List Edge} (ns : cs.flatten.Nodup)
    (pm : (endpoints m).Perm cs.flatten) (promise : ∃ w, ShortSides cs m w) :
    ShortSides cs m (start pm) := by
  obtain ⟨w,ok⟩ := promise
  have good := startFor_proper ns pm (shortRow cs) ⟨w,fun i j e ne hi hj => ok i j e ne (of_decide_eq_true hi) (of_decide_eq_true hj)⟩
  exact fun i j e ne hi hj => good i j e ne (decide_eq_true hi) (decide_eq_true hj)

/-- The same recovery can freeze only triangular rows. -/
theorem triangle_start_proper {cs : List (List Nat)} {m : List Edge} (ns : cs.flatten.Nodup)
    (pm : (endpoints m).Perm cs.flatten) (promise : ∃ w, TriangleSides cs m w) :
    TriangleSides cs m (startFor pm (frozen cs)) := by
  obtain ⟨w,ok⟩ := promise
  have good := startFor_proper ns pm (frozen cs) ⟨w,fun i j e ne hi hj => ok i j e ne (of_decide_eq_true hi) (of_decide_eq_true hj)⟩
  exact fun i j e ne hi hj => good i j e ne (decide_eq_true hi) (decide_eq_true hj)

end OrdinaryRainbowStart
#print axioms OrdinaryRainbowStart.recover
#print axioms OrdinaryRainbowStart.startFor_proper
#print axioms OrdinaryRainbowStart.start_proper
#print axioms OrdinaryRainbowStart.triangle_start_proper
