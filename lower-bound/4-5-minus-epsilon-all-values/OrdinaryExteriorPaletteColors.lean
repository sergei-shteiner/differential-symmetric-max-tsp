import OrdinaryBipartiteColors
import Mathlib.Data.List.FinRange

/-! Proper coloring of a bipartite multigraph of bounded degree. To insert
an edge, recolor only the two classes missing at its two respective ends.
Their union with the new edge has maximum degree two on both sides. -/
namespace OrdinaryExteriorPaletteColors
open Finset
variable {E V : Type} [DecidableEq E] [DecidableEq V] {k : Nat}
attribute [local instance 2000] instBEqOfDecidableEq
abbrev Hue (k : Nat) := Fin (k+1)

def Proper (L R : E → V) (es : List E) (c : E → Hue k) :=
  ∀e∈es,∀f∈es,e≠f → (L e=L f ∨ R e=R f) → c e≠c f

def missing (P : E → V) (v : V) (es : List E) (c : E → Hue k) : Hue k :=
  let used := (es.filter fun e => P e==v).map c
  ((List.finRange (k+1)).find? (fun i => decide (i∉used))).getD 0

omit [DecidableEq E] in
private theorem absent (P : E → V) (v : V) (es : List E) (c : E → Hue k)
    (room : (es.filter fun e => P e==v).length≤k) :
    ∀e∈es,P e=v → c e≠missing P v es c := by
  let used := (es.filter fun e => P e==v).map c
  have someFree : ∃i : Hue k,i∉used := by
    by_contra! h
    have eq : used.toFinset=univ := eq_univ_of_forall (fun i => List.mem_toFinset.mpr (h i))
    have cap := List.toFinset_card_le used
    rw [eq,card_univ,Fintype.card_fin] at cap
    simp only [used,List.length_map] at cap; omega
  unfold missing
  change ∀e∈es,P e=v → c e≠((List.finRange (k+1)).find? (fun i => decide (i∉used))).getD 0
  cases h : (List.finRange (k+1)).find? (fun i => decide (i∉used)) with
  | none =>
    obtain ⟨i,hi⟩ := someFree
    exact False.elim (List.find?_eq_none.mp h i (List.mem_finRange _) (decide_eq_true hi))
  | some i =>
    have ok : decide (i∉used)=true := List.find?_some (p:=fun j : Hue k => decide (j∉used)) h
    have no := of_decide_eq_true ok
    intro e he hv bad
    exact no (List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨he,by simp [hv]⟩,bad⟩)

def pairEdges (es : List E) (c : E→Hue k) (a b : Hue k) :=
  es.filter (fun f => decide (c f=a ∨ c f=b))

omit [DecidableEq E] in
private theorem pair_degree (P : E→V) (es : List E) (nd : es.Nodup) (c : E→Hue k)
    (a b : Hue k) (distinct : ∀e∈es,∀f∈es,P e=P f → c e=c f → e=f)
    (e : E) (absentHere : ∀f∈es,P f=P e → c f≠a) (v : V) :
    ((e::pairEdges es c a b).filter (fun f => P f==v)).length≤2 := by
  let fs := (pairEdges es c a b).filter (fun f => P f==v)
  have readF (f) (hf : f∈fs) : f∈es ∧ (c f=a ∨ c f=b) ∧ P f=v := by
    obtain ⟨hit,loc⟩ := List.mem_filter.mp hf
    obtain ⟨orig,col⟩ := List.mem_filter.mp hit
    exact ⟨orig,of_decide_eq_true col,beq_iff_eq.mp loc⟩
  have unique : (fs.map c).Nodup := by
    apply ((nd.filter _).filter _).map_on
    intro f hf g hg eq
    exact distinct f (readF _ hf).1 g (readF _ hg).1 ((readF _ hf).2.2.trans (readF _ hg).2.2.symm) eq
  have size := List.toFinset_card_of_nodup unique
  simp only [List.length_map] at size
  have general : (fs.map c).toFinset ⊆ {a,b} := by
    intro q hq; obtain ⟨f,hf,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
    simpa only [mem_insert,mem_singleton] using (readF f hf).2.1
  by_cases eq : P e=v
  · have one : (fs.map c).toFinset ⊆ {b} := by
      intro q hq; obtain ⟨f,hf,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
      have h := readF f hf
      exact mem_singleton.mpr (h.2.1.resolve_left (absentHere f h.1 (h.2.2.trans eq.symm)))
    have cap := card_le_card one; rw [size,card_singleton] at cap
    simpa only [List.filter_cons,beq_iff_eq.mpr eq,ite_true,List.length_cons] using Nat.succ_le_succ cap
  · have cap := (card_le_card general).trans (card_insert_le a {b})
    rw [size,card_singleton] at cap
    simpa only [List.filter_cons,beq_eq_false_iff_ne.mpr eq,Bool.false_eq_true,ite_false] using cap

private def repaint (L R : E→V) (e : E) (es : List E) (c : E→Hue k) : E→Hue k :=
  let a := missing L (L e) es c; let b := missing R (R e) es c
  if a=b then fun f => if f=e then a else c f else
    let edges := e::pairEdges es c a b
    let t := OrdinaryBipartiteColors.colorTable L R edges
    fun f => if f∈edges then if (t.lookup f).getD 0=0 then a else b else c f

private theorem repaint_proper (L R : E→V) (e : E) (es : List E) (nd : (e::es).Nodup) (c : E→Hue k)
    (old : Proper L R es c) (roomL : (es.filter (fun f => L f==L e)).length≤k)
    (roomR : (es.filter (fun f => R f==R e)).length≤k) : Proper L R (e::es) (repaint L R e es c) := by
  obtain ⟨fresh,simple⟩ := List.nodup_cons.mp nd
  let a := missing L (L e) es c; let b := missing R (R e) es c
  have la := absent L (L e) es c roomL
  have rb := absent R (R e) es c roomR
  by_cases ab : a=b
  · have free (f) (hf : f∈es) (share : L f=L e ∨ R f=R e) : c f≠a := by
      rcases share with h|h
      · exact la f hf h
      · rw [ab]; exact rb f hf h
    intro f hf g hg ne share
    unfold repaint
    dsimp only
    rw [if_pos ab]
    rcases List.mem_cons.mp hf with rfl|hf <;> rcases List.mem_cons.mp hg with rfl|hg
    · exact (ne rfl).elim
    · simpa [Ne.symm ne] using Ne.symm (free _ hg (share.imp Eq.symm Eq.symm))
    · have hp : f∈es := (List.mem_cons.mp hf).resolve_left ne
      simpa [ne] using free _ hp share
    · simpa [show f≠e from fun h => fresh (h ▸ hf),show g≠e from fun h => fresh (h ▸ hg)] using old f hf g hg ne share
  · let es' := e::pairEdges es c a b
    have nl : es'.Nodup := List.nodup_cons.mpr ⟨fun h => fresh (List.mem_filter.mp h).1,simple.filter _⟩
    have lc := pair_degree L es simple c a b
      (fun f hf g hg h q => by_contra fun ne => old f hf g hg ne (.inl h) q) e la
    have rc : ∀v, (es'.filter (fun f => R f==v)).length≤2 := by
      have h := pair_degree R es simple c b a
        (fun f hf g hg h q => by_contra fun ne => old f hf g hg ne (.inr h) q) e rb
      simpa only [es',pairEdges,or_comm (a:=_ =b) (b:=_ =a)] using h
    let tint := OrdinaryBipartiteColors.color L R es'
    have two := OrdinaryBipartiteColors.first_two_colors L R es' lc rc
    have proper := OrdinaryBipartiteColors.color_spec L R es' nl (fun v => (lc v).trans (by decide)) (fun v => (rc v).trans (by decide))
    let swap (f : E) := if tint f=0 then a else b
    have inside (f) (hf : f∈es') : repaint L R e es c f=swap f := by
      unfold repaint
      dsimp only
      rw [if_neg ab]
      change (if f∈es' then _ else _) = _
      rw [if_pos hf]; rfl
    have outside (f) (hf : f∈e::es) (no : f∉es') : repaint L R e es c f=c f ∧ c f≠a ∧ c f≠b ∧ f∈es := by
      have notHead : f≠e := fun h => no (h ▸ (.head _))
      have ht := (List.mem_cons.mp hf).resolve_left notHead
      have blocked (eq : c f=a ∨ c f=b) : False := no (.tail _ (List.mem_filter.mpr ⟨ht,decide_eq_true eq⟩))
      refine ⟨?_,fun h => blocked (.inl h),fun h => blocked (.inr h),ht⟩
      unfold repaint
      dsimp only
      rw [if_neg ab]
      change (if f∈es' then _ else _) = _
      rw [if_neg no]
    have diff (f g) (hf : f∈es') (hg : g∈es') (ne : f≠g) (share : L f=L g ∨ R f=R g) : swap f≠swap g := by
      have cols := proper f hf g hg ne share; change tint f≠tint g at cols
      have ff := two _ hf; change tint f≠2 at ff
      have gg := two _ hg; change tint g≠2 at gg
      intro eq
      by_cases u : tint f=0 <;> by_cases v : tint g=0 <;> simp [swap,u,v,ab,Ne.symm ab] at eq
      · exact cols (u.trans v.symm)
      · have val : ∀i : Fin 3,i≠0 → i≠2 → i=1 := by decide
        exact cols ((val _ u ff).trans (val _ v gg).symm)
    have either (f) : swap f=a ∨ swap f=b := by unfold swap; split <;> simp
    intro f hf g hg ne share
    by_cases ff : f∈es' <;> by_cases gg : g∈es'
    · simpa only [inside f ff,inside g gg] using diff f g ff gg ne share
    · obtain ⟨eq,x,y,_⟩ := outside g hg gg
      rw [inside f ff,eq]; rcases either f with h|h <;> rw [h] <;> first | exact Ne.symm x | exact Ne.symm y
    · obtain ⟨eq,x,y,_⟩ := outside f hf ff
      rw [eq,inside g gg]; rcases either g with h|h <;> rw [h] <;> assumption
    · obtain ⟨u,_,_,it⟩ := outside f hf ff
      obtain ⟨v,_,_,jt⟩ := outside g hg gg
      rw [u,v]; exact old f it g jt ne share

private def read (t : List (E × Hue k)) (e : E) : Hue k := (t.lookup e).getD 0

private theorem read_map (es : List E) (c : E → Hue k) (e : E) (h : e∈es) :
    read (es.map (fun x => (x,c x))) e=c e := by
  induction es with
  | nil => simp at h
  | cons f es ih =>
    by_cases eq : f=e
    · subst f; simp [read]
    · have he := (List.mem_cons.mp h).resolve_left (Ne.symm eq)
      simpa [read,List.lookup_cons,beq_eq_false_iff_ne.mpr (Ne.symm eq)] using ih he

/-- Cache the colors of the current list before inserting the next edge. -/
def table (k : Nat) (L R : E → V) : List E → List (E × Hue k)
  | [] => []
  | e::es => let c := read (table k L R es)
             let p := repaint L R e es c
             (e::es).map (fun f => (f,p f))

def color (k : Nat) (L R : E → V) (es : List E) : E→Hue k := read (table k L R es)

theorem correct (L R : E → V) (es : List E) (nd : es.Nodup)
    (left : ∀v,(es.filter fun e => L e==v).length≤k+1)
    (right : ∀v,(es.filter fun e => R e==v).length≤k+1) : Proper L R es (color k L R es) := by
  induction es with
  | nil => simp [Proper]
  | cons e es ih =>
    have tail (P : E→V) (cap : ∀v,((e::es).filter fun f => P f==v).length≤k+1) (v : V) :
        (es.filter fun f => P f==v).length≤k+1 := by
      have h := cap v
      by_cases hp : P e=v <;> simp [hp,List.filter_cons] at h <;> omega
    have room (P : E→V) (cap : ∀v,((e::es).filter fun f => P f==v).length≤k+1) :
        (es.filter fun f => P f==P e).length≤k := by
      have h := cap (P e); simp [List.filter_cons] at h; omega
    have old := ih (List.nodup_cons.mp nd).2 (tail L left) (tail R right)
    have done := repaint_proper L R e es nd (color k L R es) old (room L left) (room R right)
    intro f hf g hg ne share
    have atRow (j) (hj : j∈e::es) : color k L R (e::es) j=repaint L R e es (color k L R es) j :=
      read_map _ _ _ hj
    rw [atRow _ hf,atRow _ hg]
    exact done f hf g hg ne share

end OrdinaryExteriorPaletteColors
#print axioms OrdinaryExteriorPaletteColors.correct
