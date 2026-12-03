import OrdinaryExteriorPaletteBipartite

/-! Obtain a bipartition from the crossing edges, without an external
certificate. Each vertex stores its component representative and a bit
measured relative to that representative. -/
namespace OrdinaryExteriorPaletteSides
variable {V : Type} [DecidableEq V]
attribute [local instance 2000] instBEqOfDecidableEq

private abbrev Table (V : Type) := List (V × (V × Bool))
private def read (t : Table V) (x : V) := (t.lookup x).getD (x,false)
private def merge (a b p : V × Bool) : V × Bool :=
  if p.1=b.1 then (a.1,if a.2=b.2 then !p.2 else p.2) else p

private def table (vs : List V) : List (V × V) → Table V
  | [] => []
  | (u,v)::es =>
    let t := table vs es
    let a := read t u
    let b := read t v
    vs.map (fun x => (x,merge a b (read t x)))

private theorem read_map (vs : List V) (f : V → V × Bool) (x : V) (hx : x∈vs) :
    read (vs.map (fun v => (v,f v))) x=f x := by
  induction vs with
  | nil => simp at hx
  | cons v vs ih =>
    by_cases eq : v=x
    · subst v; simp [read]
    · have h := (List.mem_cons.mp hx).resolve_left (Ne.symm eq)
      simpa [read,List.lookup_cons,beq_eq_false_iff_ne.mpr (Ne.symm eq)] using ih h

private theorem join_bit (a b p : V × Bool) (s : V→Bool) (u v x : V)
    (hu : a.2=xor (s u) (s a.1)) (hv : b.2=xor (s v) (s b.1))
    (hx : p.2=xor (s x) (s p.1)) (opp : s u≠s v) :
    (merge a b p).2=xor (s x) (s (merge a b p).1) := by
  by_cases eq : p.1=b.1
  · rw [eq] at hx
    simp only [merge,if_pos eq]
    rw [hu,hv,hx]
    exact (by decide : ∀u v a b x : Bool,u≠v →
      (if xor u a=xor v b then !xor x b else xor x b)=xor x a) _ _ _ _ _ opp
  · simpa only [merge,if_neg eq] using hx

private theorem spec (vs : List V) (es : List (V × V))
    (valid : ∀p∈es,p.1∈vs ∧ p.2∈vs) (s : V→Bool) (bip : ∀p∈es,s p.1≠s p.2) :
    let t := read (table vs es)
    (∀x∈vs,(t x).2=xor (s x) (s (t x).1)) ∧ ∀p∈es,(t p.1).1=(t p.2).1 := by
  induction es with
  | nil =>
    simp [table,read]
  | cons e es ih =>
    obtain ⟨u,v⟩ := e
    let t := read (table vs es)
    let a := t u; let b := t v
    have old := ih (fun p hp => valid p (.tail _ hp)) (fun p hp => bip p (.tail _ hp))
    have ab := valid (u,v) (.head _)
    have opp := bip (u,v) (.head _)
    have step (x) (hx : x∈vs) : read (table vs ((u,v)::es)) x=merge a b (t x) :=
      read_map _ _ _ hx
    constructor
    · intro x hx
      rw [step x hx]
      exact join_bit a b (t x) s u v x (old.1 _ ab.1) (old.1 _ ab.2) (old.1 _ hx) opp
    · intro p hp
      obtain ⟨hu,hv⟩ := valid p hp
      rw [step _ hu,step _ hv]
      rcases List.mem_cons.mp hp with rfl|hp
      · change (merge a b a).1=(merge a b b).1
        by_cases eq : a.1=b.1 <;> simp [merge,eq]
      · have reps := old.2 p hp; change (t p.1).1=(t p.2).1 at reps
        by_cases eq : (t p.1).1=b.1
        · simp only [merge,if_pos eq,if_pos (reps.symm.trans eq)]
        · simp only [merge,if_neg eq,if_neg (fun h => eq (reps.trans h)),reps]

private def vertices (es : List (V × V)) := es.flatMap (fun p => [p.1,p.2])

def side (es : List (V × V)) (v : V) := (read (table (vertices es) es) v).2

theorem correct (es : List (V × V)) (bip : ∃s : V→Bool,∀p∈es,s p.1≠s p.2) :
    ∀p∈es,side es p.1≠side es p.2 := by
  obtain ⟨s,hs⟩ := bip
  have valid (p) (hp : p∈es) : p.1∈vertices es ∧ p.2∈vertices es :=
    ⟨List.mem_flatMap.mpr ⟨_,hp,by simp⟩,List.mem_flatMap.mpr ⟨_,hp,by simp⟩⟩
  let t := read (table (vertices es) es)
  obtain ⟨bits,reps⟩ := spec (vertices es) es valid s hs
  intro p hp
  obtain ⟨hu,hv⟩ := valid p hp
  unfold side
  rw [bits p.1 hu,bits p.2 hv,reps p hp]
  have ne := hs p hp
  generalize s (t p.2).1 = b
  cases a : s p.1 <;> cases c : s p.2 <;> simp_all

end OrdinaryExteriorPaletteSides
#print axioms OrdinaryExteriorPaletteSides.correct
