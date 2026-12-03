import OrdinaryHallCoordinatedExchange
import OrdinaryFiveSimpleSource
import OrdinarySquareInitialMatching

/-! Read directed physical incidences from the chosen third factor. An
unchanged original edge contributes its two endpoint incidences. A selected
gadget port contributes just the city endpoint of its own half-edge. -/
namespace OrdinaryHallCoordinatedSource
open OrdinaryHallCoordinatedExchange OrdinaryHallCoordinated OrdinaryHallMatching OrdinaryHallDeficit
open OrdinaryColors OrdinaryCoverAssembly OrdinaryCoverGraph OrdinaryCoverGadgets OrdinaryCoverCatalogue
open OrdinaryRelaxedCover OrdinaryTourLift OrdinaryDual OrdinaryCoverDecode OrdinaryCoverOutput
open OrdinaryRequestedSquares Finset
open scoped BigOperators
variable {n : Nat}

def projection (d : Data n) : Edges d → Edge
  | ⟨none,p⟩ => plainEdge (plain d) p
  | ⟨some i,t⟩ => kiteEdge (shape d i) (city d i) (Fin.ofNat' 6 (t.val/2))

def other (x : Nat) (e : Edge) := if x=e.1 then e.2 else e.1

def ports (d : Data n) (X : TagSet d) (v : Fin n) :=
  X.filter (fun t => 0 < degreeAt (network d) (.inl v) t)

def inc (d : Data n) (X : TagSet d) (x : Nat) : Finset Nat :=
  if h : x<n then (ports d X ⟨x,h⟩).image (fun t => other x (projection d t)) else ∅

theorem capacity (d : Data n) (X : TagSet d) (ok : Feasible (network d) (required d) X)
    (x : Nat) : (inc d X x).card ≤ 2 := by
  unfold inc
  split
  next h =>
    let v : Fin n := ⟨x,h⟩
    apply card_image_le.trans
    have load := ok (.inl v)
    change (∑ e ∈ X, degreeAt (network d) (.inl v) e)=2 at load
    rw [←load]
    have estimate := sum_le_sum (s:=X) (g:=fun t => degreeAt (network d) (.inl v) t)
      (f:=fun t => if 0 < degreeAt (network d) (.inl v) t then 1 else 0)
      (fun t _ => by dsimp only; split <;> omega)
    simpa [← Finset.sum_filter,ports] using estimate
  next => simp

private theorem other_side (x y : Nat) : other x (edge x y)=y ∧ other y (edge x y)=x := by
  simp only [other,edge]; split_ifs <;> omega

private theorem port_hit (d : Data n) (X : TagSet d) {x : Fin n} {y : Nat} {t : Edges d}
    (mem : t ∈ X) (pos : 0<degreeAt (network d) (.inl x) t) (read : other x.val (projection d t)=y) :
    y∈inc d X x.val := by
  unfold inc
  rw [dif_pos x.isLt]
  exact mem_image.mpr ⟨t,mem_filter.mpr ⟨mem,pos⟩,read⟩

private def halfTag (e : Fin 6) (b : Bool) : Tag := ⟨2*e.val+b.toNat,by cases b <;> have := e.isLt <;> simp <;> omega⟩
private theorem half_id : ∀ (e : Fin 6) (b : Bool), Fin.ofNat' 6 ((halfTag e b).val/2)=e := by decide
private theorem half_left : ∀ (sh : Kite) (e : Fin 6) (b : Bool), e.val < (edges sh).length →
    (ends sh (halfTag e b)).1 = .inl (if b then (endsOf sh e).2 else (endsOf sh e).1) := by
  intro sh; cases sh <;> decide

private theorem local_hit (d : Data n) (X : TagSet d) (i : K d) (e : Fin 6) (b : Bool)
    (live : e.val < (edges (shape d i)).length) (yes : halfTag e b ∈ restrict X (some i)) :
    let a := (city d i (endsOf (shape d i) e).1).val
    let z := (city d i (endsOf (shape d i) e).2).val
    if b then a ∈ inc d X z else z ∈ inc d X a := by
  let L := city d i (endsOf (shape d i) e).1
  let R := city d i (endsOf (shape d i) e).2
  let v := if b then R else L
  let ti : Edges d := ⟨some i,halfTag e b⟩
  have node : (network d).left ti = .inl v := by
    have le := half_left (shape d i) e b live
    change (OrdinaryCoverGraph.graph (shape d i)).left (halfTag e b) = _ at le
    let lift (u : Local) : Fin n ⊕ Fin 18 := match u with
      | .inl x => .inl (city d i x)
      | .inr a => .inr a
    change inj (A:=Aux) (some i) (lift ((OrdinaryCoverGraph.graph (shape d i)).left (halfTag e b))) = .inl v
    rw [le]; cases b <;> rfl
  have pos : 0 < degreeAt (network d) (.inl v) ti := by
    simp [degreeAt,node,eq_comm]
  have tagIn : ti∈X := (mem_filter.mp yes).2
  have proj : projection d ti=edge L.val R.val := by
    change kiteEdge (shape d i) (city d i) (Fin.ofNat' 6 ((halfTag e b).val/2))=_
    rw [half_id]; rfl
  cases b
  · exact port_hit d X tagIn pos (proj ▸ (other_side L.val R.val).1)
  · exact port_hit d X tagIn pos (proj ▸ (other_side L.val R.val).2)

private theorem plain_hit (d : Data n) (X : TagSet d) (p : P d) (mem : p∈restrict X none) :
    ((plain d).right p).val ∈ inc d X ((plain d).left p).val ∧
    ((plain d).left p).val ∈ inc d X ((plain d).right p).val := by
  let ti : Edges d := ⟨none,p⟩
  have tagIn : ti∈X := (mem_filter.mp mem).2
  have le : (network d).left ti=.inl ((plain d).left p) := rfl
  have ri : (network d).right ti=.inl ((plain d).right p) := rfl
  constructor
  · apply port_hit d X tagIn (by simp [degreeAt,le,eq_comm])
    exact (other_side _ _).1
  · apply port_hit d X tagIn (by simp [degreeAt,ri,eq_comm])
    exact (other_side _ _).2

private theorem same_ends {a b x y : Nat} :
    edge a b=edge x y ↔ (a=x ∧ b=y) ∨ (a=y ∧ b=x) := by
  simp only [edge,Prod.mk.injEq]; omega

private theorem as_whole (d : Data n) (X : TagSet d) (a b : Nat)
    (both : b∈inc d X a ∧ a∈inc d X b) :
    ∀ x y, edge x y=edge a b → y∈inc d X x ∧ x∈inc d X y := by
  intro x y eq
  rcases same_ends.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact both
  · exact both.symm

private theorem as_partial (d : Data n) (X : TagSet d) (a b : Nat)
    (somePort : b∈inc d X a ∨ a∈inc d X b) :
    ∀ x y, edge x y=edge a b → y∈inc d X x ∨ x∈inc d X y := by
  intro x y eq
  rcases same_ends.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact somePort
  · exact somePort.symm

private theorem port_count (sh : Kite) (Y : Finset Tag) (e : Fin 6)
    (live : e.val < (edges sh).length) :
    multiplicity sh Y e = (if halfTag e false∈Y then 1 else 0) +
      (if halfTag e true∈Y then 1 else 0) := by
  have h0 : 2*e.val<34 := by have := e.isLt; omega
  have h1 : 2*e.val+1<34 := by omega
  simp [multiplicity,weightedPorts,live,count,selected,halfTag,bit,h0,h1]

private theorem is_live (sh : Kite) (Y : Finset Tag) (e : Fin 6) (nz : multiplicity sh Y e ≠ 0) :
    e.val < (edges sh).length := by
  by_contra absent
  exact nz (by simp [multiplicity,weightedPorts,absent,count])

theorem whole_support (d : Data n) (X : TagSet d) (x y : Nat)
    (selected : edge x y∈(rounded d X [] [] []).whole) : y∈inc d X x ∧ x∈inc d X y := by
  change edge x y ∈ plainBag (plain d) (plains d) X ++ kiteBag (shape d) (city d) (indices d)
    (fun i => whole (shape d i) (restrict X (some i))) at selected
  rcases List.mem_append.mp selected with plainMem|kiteMem
  · obtain ⟨p,h,eq⟩ := List.mem_map.mp plainMem
    exact as_whole d X _ _ (plain_hit d X p (of_decide_eq_true (List.mem_filter.mp h).2)) x y eq.symm
  · obtain ⟨i,_,localMem⟩ := List.mem_flatMap.mp kiteMem
    obtain ⟨e,he,eq⟩ := List.mem_map.mp localMem
    have count : multiplicity (shape d i) (restrict X (some i)) e=2 := beq_iff_eq.mp (List.mem_filter.mp he).2
    have live := is_live _ _ _ (by omega : multiplicity (shape d i) (restrict X (some i)) e≠0)
    rw [port_count _ _ _ live] at count
    have selectedBoth (b : Bool) : halfTag e b∈restrict X (some i) := by
      cases b <;> split_ifs at count <;> first | assumption | omega
    exact as_whole d X _ _ ⟨local_hit d X i e false live (selectedBoth false),
      local_hit d X i e true live (selectedBoth true)⟩ x y eq.symm

/-- All assignments of single half-edges to one side of the rounding are
covered at once. The result requires only membership in the actual set of
single edges for every edge that is selected. -/
theorem rounded_support (d : Data n) (X : TagSet d) (part : K d → List (Fin 6))
    (sub : ∀ i e, e∈part i → e∈single (shape d i) (restrict X (some i))) (x y : Nat)
    (selected : edge x y ∈ (rounded d X [] [] []).whole ++ kiteBag (shape d) (city d) (indices d) part) :
    y∈inc d X x ∨ x∈inc d X y := by
  rcases List.mem_append.mp selected with allE|oneE
  · exact Or.inl (whole_support d X x y allE).1
  obtain ⟨i,_,mem⟩ := List.mem_flatMap.mp oneE
  obtain ⟨e,he,eq⟩ := List.mem_map.mp mem
  have count : multiplicity (shape d i) (restrict X (some i)) e=1 :=
    beq_iff_eq.mp (List.mem_filter.mp (sub i e he)).2
  have live := is_live _ _ _ (by omega : multiplicity (shape d i) (restrict X (some i)) e≠0)
  rw [port_count _ _ _ live] at count
  have choice : halfTag e false ∈ restrict X (some i) ∨ halfTag e true ∈ restrict X (some i) := by
    split_ifs at count <;> first | solve | left; assumption | right; assumption | omega
  apply as_partial d X _ _ _ x y eq.symm
  rcases choice with left|right
  · exact Or.inl (local_hit d X i e false live left)
  · exact Or.inr (local_hit d X i e true live right)

def WholeCycle (bag : List Edge) (vs : Finset Nat) : Prop :=
  ∀ x∈vs, ∃ y∈vs, ∃ z∈vs, x≠y ∧ x≠z ∧ y≠z ∧ edge x y∈bag ∧ edge x z∈bag

/-- Two distinct original whole neighbors exhaust the actual third factor
at every vertex of a supplied cycle. -/
theorem closed (d : Data n) (X : TagSet d) (ok : Feasible (network d) (required d) X) (vs : Finset Nat)
    (cyc : WholeCycle (rounded d X [] [] []).whole vs) : Closed (inc d X) vs := by
  apply closed_of_two _ _ (fun x _ => capacity d X ok x)
  intro x hx
  obtain ⟨y,hy,z,hz,_,_,ne,ey,ez⟩ := cyc x hx
  exact ⟨y,hy,z,hz,ne,(whole_support d X x y ey).1,(whole_support d X x z ez).1⟩

open OrdinaryFactor OrdinaryInitialOptimization OrdinaryInitialPipeline
variable {C : Type} [Fintype C] [DecidableEq C]

def localEdges (d : Data n) (m : List Edge) (k : K d) :=
  let vs := (d.cycles.get k.val).map Fin.val
  m.filter (fun e => e.1∈vs ∧ e.2∈vs)

def slotAt (d : Data n) (m : List Edge) (k : K d) (s : Bool) :=
  (localEdges d m k)[s.toNat]?

def reads (d : Data n) (m : List Edge) (cycles : C → Finset Nat) (c : C) : Finset (K d × Bool) :=
  univ.filter (fun x => (slotAt d m x.1 x.2).any (fun e => e.1∈cycles c ∨ e.2∈cycles c))

omit [Fintype C] [DecidableEq C] in
private theorem mem_reads (d : Data n) (m : List Edge) (cy : C → Finset Nat) (c : C) (k : K d) (s : Bool) :
    (k,s)∈reads d m cy c ↔ ∃ e, slotAt d m k s=some e ∧ (e.1∈cy c ∨ e.2∈cy c) := by
  cases h : slotAt d m k s <;> simp [reads,h]

theorem request_capacity (d : Data n) (m : List Edge) (cycles : C → Finset Nat)
    (disjoint : ∀ a b, a≠b → Disjoint (cycles a) (cycles b)) (e : K d × Bool) :
    (neighbors (reads d m cycles) e).card ≤ 2 := by
  let containing (x : Nat) := univ.filter (fun c => x ∈ cycles c)
  have one (x : Nat) : (containing x).card ≤ 1 := card_le_one.mpr (by
    intro a ha b hb
    by_contra diff
    exact disjoint_left.mp (disjoint a b diff) (mem_filter.mp ha).2 (mem_filter.mp hb).2)
  obtain ⟨k,s⟩ := e
  cases slot : slotAt d m k s with
  | none =>
    have empty : neighbors (reads d m cycles) (k,s)=∅ := by
      ext c; simp [neighbors,mem_reads,slot]
    simp [empty]
  | some e =>
    have sub : neighbors (reads d m cycles) (k,s) ⊆ containing e.1 ∪ containing e.2 := by
      intro c hc
      obtain ⟨v,hv,visit⟩ := (mem_reads ..).mp (mem_filter.mp hc).2
      have eq := Option.some.inj (slot.symm.trans hv)
      subst v; simpa [containing] using visit
    exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add (one _) (one _)))

private def endOf (e : Edge) (b : Bool) := if b then e.2 else e.1

def site (d : Data n) (m : List Edge) (k : K d) (s b : Bool) :=
  endOf ((slotAt d m k s).getD (0,0)) b

theorem matching_unique (m : List Edge) (nd : (endpoints m).Nodup)
    {e f : Edge} (he : e∈m) (hf : f∈m) {x : Nat}
    (touchE : x=e.1 ∨ x=e.2) (touchF : x=f.1 ∨ x=f.2) : e=f := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp he
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hf
  have between := List.pairwise_iff_get.mp (List.nodup_flatMap.mp nd).2
  have a : x∈[(m.get i).1,(m.get i).2] := by simpa using touchE
  have b : x∈[(m.get j).1,(m.get j).2] := by simpa using touchF
  rcases lt_trichotomy i.val j.val with h|h|h
  · exact False.elim ((between i j h) a b)
  · rw [Fin.ext h]
  · exact False.elim ((between j i h) b a)

private theorem pair_at (m : List Edge) (nd : (endpoints m).Nodup)
    (strict : ∀ e∈m, e.1 < e.2) {e : Edge} (he : e∈m) (b : Bool) (v : Nat) :
    edge (endOf e b) v ∈ m ↔ v=endOf e (!b) := by
  have normalized : edge e.1 e.2=e := by
    have le := (strict e he).le; simp [edge,Nat.min_eq_left le,Nat.max_eq_right le]
  have atCity : endOf e b=e.1 ∨ endOf e b=e.2 := by cases b <;> simp [endOf]
  have touches : ∀ a z : Nat, a=(edge a z).1 ∨ a=(edge a z).2 := by
    intro a z; simp [edge]; omega
  constructor
  · intro hm
    have same := matching_unique m nd hm he (touches _ _) atCity
    rw [←normalized] at same
    rcases same_ends.mp same with ⟨h,g⟩|⟨h,g⟩ <;> cases b <;> simp_all [endOf]
  · rintro rfl
    cases b
    · simpa only [endOf,Bool.not_false,Bool.false_eq_true,if_false,if_true,normalized] using he
    · have eq : edge e.2 e.1=e := (show edge e.2 e.1=edge e.1 e.2 by simp [edge,min_comm,max_comm]).trans normalized
      simpa only [endOf,Bool.not_true,Bool.false_eq_true,if_false,if_true,eq] using he

/-- All Source fields now come from the original matching list, the third
selection, and the supplied family of disjoint whole cycles. The two
distinguished edges are read directly from the actual marked cover row. -/
def source (d : Data n) (X : TagSet d) (ok : Feasible (network d) (required d) X)
    (m : List Edge) (strict : ∀ e∈m, e.1<e.2) (nd : (endpoints m).Nodup)
    (cycles : C → Finset Nat) (disjoint : ∀ a b, a≠b → Disjoint (cycles a) (cycles b))
    (whole : ∀ c, WholeCycle (rounded d X [] [] []).whole (cycles c))
    (part : K d → List (Fin 6)) (sub : ∀ i e, e∈part i → e∈single (shape d i) (restrict X (some i)))
    {c : C} {k : K d} (ex : Exceptional (reads d m cycles) c k) : Source (reads d m cycles) k := by
  have has (s) : ∃ e, slotAt d m k s=some e ∧ (e.1∈cycles c ∨ e.2∈cycles c) :=
    (mem_reads ..).mp (by cases s; exact ex.1.2.2.1; exact ex.1.2.2.2)
  choose e lookup member using has
  have coord (s b) : site d m k s b=endOf (e s) b := by simp [site,lookup]
  have selected (s) : e s∈m := by
    obtain ⟨len,eq⟩ := List.getElem?_eq_some_iff.mp (lookup s)
    exact (List.mem_filter.mp (eq ▸ List.getElem_mem (l:=localEdges d m k) len)).1
  have ordered (s) := strict _ (selected s)
  have eDistinct : e false ≠ e true := by
    have a := lookup false
    have b := lookup true
    let l := localEdges d m k
    change l[0]?=some (e false) at a
    change l[1]?=some (e true) at b
    have distinct : l.Nodup := by
      apply List.Nodup.filter _ _
      apply (List.nodup_flatMap.mp nd).2.imp
      intro x y dis eq
      subst y; exact dis (a:=x.1) (by simp) (by simp)
    obtain ⟨i,hi⟩ := List.getElem?_eq_some_iff.mp a
    obtain ⟨j,hj⟩ := List.getElem?_eq_some_iff.mp b
    intro eq
    have pos := distinct.getElem_inj_iff.mp (hi.trans (eq.trans hj.symm))
    omega
  refine ⟨site d m k,?_,cycles,?_,disjoint,inc d X,fun a => closed d X ok _ (whole a),m.toFinset,
    ((rounded d X [] [] []).whole ++ kiteBag (shape d) (city d) (indices d) part).toFinset,
    fun x y h => rounded_support d X part sub _ _ (List.mem_toFinset.mp h),?_⟩
  · rintro ⟨s,u⟩ ⟨t,v⟩ eq
    change site d m k s u=site d m k t v at eq
    rw [coord,coord] at eq
    have touched (x : Edge) (b : Bool) : endOf x b=x.1 ∨ endOf x b=x.2 := by cases b <;> simp [endOf]
    have same := matching_unique m nd (selected s) (selected t) (touched (e s) u) (eq ▸ touched (e t) v)
    have st : s=t := by cases s <;> cases t <;> simp_all
    subst t
    have strictS := ordered s
    have uv : u=v := by cases u <;> cases v <;> simp only [endOf,Bool.false_eq_true,if_false,if_true] at eq ⊢ <;> first | rfl | omega
    rw [uv]
  · intro a s
    rw [mem_reads]
    simp only [lookup,Option.some.injEq,exists_eq_left']
    constructor
    · rintro (a|a)
      · exact ⟨false,by simpa [coord,endOf] using a⟩
      · exact ⟨true,by simpa [coord,endOf] using a⟩
    · rintro ⟨v,hv⟩
      rw [coord] at hv
      cases v
      · exact Or.inl hv
      · exact Or.inr hv
  · intro s j v; rw [List.mem_toFinset,coord,coord]; exact pair_at m nd strict (selected s) j v

theorem triangle_complete {bag : List Edge} {vs : Finset Nat} (cy : WholeCycle bag vs)
    (len : vs.card=3) {x y : Nat} (hx : x∈vs) (hy : y∈vs) (diff : x≠y) : edge x y∈bag := by
  obtain ⟨u,hu,v,hv,xu,xv,uv,eu,ev⟩ := cy x hx
  have sub : ({x,u,v} : Finset Nat) ⊆ vs := by simpa [insert_subset_iff] using And.intro hx (And.intro hu hv)
  have eq := eq_of_subset_of_card_le sub (by simp [len,xu,xv,uv])
  rw [←eq] at hy
  simp only [mem_insert,mem_singleton] at hy
  rcases hy with rfl|rfl|rfl
  · contradiction
  · exact eu
  · exact ev

def slotEdge (d : Data n) (m : List Edge) (k : K d) (s : Bool) :=
  edge (site d m k s false) (site d m k s true)

def base (d : Data n) (X : TagSet d) (part : K d → List (Fin 6)) :=
  ((rounded d X [] [] []).whole ++ kiteBag (shape d) (city d) (indices d) part).toFinset

def Served (d : Data n) (X : TagSet d) (m : List Edge) (cycles : C → Finset Nat)
    (part : K d → List (Fin 6)) (forward : C → K d → Bool) : Prop :=
    let raw := reads d m cycles
    ∃ (p : C → K d × Bool) (reverse : C → Bool) (pivot : K d → Option C),
      Function.Injective p ∧ (∀ c, p c∈raw c) ∧
      ∀ a b, a≠b → key (sourceMerge raw) (p a)=key (sourceMerge raw) (p b) →
        let k := (p a).1
        ∃ c, pivot k=some c ∧ (p c).1=k ∧ Exceptional raw c k ∧
          ∃ x∈cycles c, ∃ y∈cycles c,
            let s := xor (forward c k) (reverse c)
            let A := after m.toFinset (base d X part) (edge x y) (slotEdge d m k s)
            (∃ j, x=site d m k s j) ∧ (∀ i j, y≠site d m k i j) ∧
            s=(p c).2 ∧ edge x y∈(rounded d X [] [] []).whole ∧
            A.count (edge x y)=0 ∧ A.count (slotEdge d m k s)=2 ∧
            ∀ z, z≠c → (p z).1=k → A.count (slotEdge d m k (p z).2)=1 ∧
              ∀ j v, A.count (edge (site d m k (p z).2 j) v) ≤ 1

theorem selected_schedules (d : Data n) (X : TagSet d) (ok : Feasible (network d) (required d) X)
    (m : List Edge) (strict : ∀ e∈m, e.1<e.2) (nd : (endpoints m).Nodup)
    (cycles : C → Finset Nat) (disjoint : ∀ a b, a≠b → Disjoint (cycles a) (cycles b))
    (whole : ∀ c, WholeCycle (rounded d X [] [] []).whole (cycles c))
    (lengths : ∀ c, (cycles c).card=3 ∨ 5≤(cycles c).card)
    (qualify : ∀ c, (reads d m cycles c).card=(cycles c).card)
    (part : K d → List (Fin 6)) (sub : ∀ i e, e∈part i → e∈single (shape d i) (restrict X (some i)))
    (forward : C → K d → Bool) : Served d X m cycles part forward := by
  classical
  let raw := reads d m cycles
  have size (a) : (raw a).card=3 ∨ 5≤(raw a).card := by
    change (reads d m cycles a).card=3 ∨ 5≤(reads d m cycles a).card
    rw [qualify a]; exact lengths a
  obtain ⟨p,rev,pivot,inj,hit,serve⟩ := coordinated raw size (request_capacity d m cycles disjoint) forward
  refine ⟨p,rev,pivot,inj,hit,?_⟩
  intro a b diff clash
  obtain ⟨c,pc,siteC,ex,perform⟩ := serve a b diff clash
  let k := (p a).1
  let D := source d X ok m strict nd cycles disjoint whole part sub ex
  have len : (cycles c).card=3 := (qualify c).symm.trans ex.1.1
  have full (u : Nat) (hu : u∈D.cycle c) (v : Nat) (hv : v∈D.cycle c) (ne : u≠v) : edge u v∈D.base :=
    List.mem_toFinset.mpr (List.mem_append_left _ (triangle_complete (whole c) len hu hv ne))
  obtain ⟨T,eq,_,_,removed,two,rest⟩ := perform D len full
  let side := xor (forward c k) (rev c)
  let x := T.tail side
  let y := T.outside
  have cx : x∈D.cycle c := by rw [T.cities]; cases h : side <;> simp [x,Source.Triangle.tail,h]
  have cy : y∈D.cycle c := by rw [T.cities]; simp [y]
  have ne : x≠y := Ne.symm (T.externalCity side (T.corner side))
  exact ⟨c,pc,siteC,ex,x,cx,y,cy,⟨T.corner side,rfl⟩,T.externalCity,eq,
    triangle_complete (whole c) len cx cy ne,removed,two,rest⟩

/-- All inputs are actual original selections except the supplied family of
requesting cycles (its vertex sets, incident-slot count and whole edges)
and the choice of one subset of the actual singly selected halves.
The forward bit states which of the repeating triangle's two square slots
carries its outgoing edge in the reference orientation. -/
theorem from_matchings (large : 5≤n) (first : First n 2) (matching : First n 1)
    (third : Perfect (network (relaxed large first matching)) (required (relaxed large first matching)))
    (cycles : C → Finset Nat) (disjoint : ∀ a b, a≠b → Disjoint (cycles a) (cycles b))
    (whole : ∀ c, WholeCycle (rounded (relaxed large first matching) (chosen third) [] [] []).whole (cycles c))
    (lengths : ∀ c, (cycles c).card=3 ∨ 5≤(cycles c).card)
    (qualify : ∀ c, (reads (relaxed large first matching) (edgeList (chosen matching)) cycles c).card=(cycles c).card)
    (part : K (relaxed large first matching) → List (Fin 6))
    (sub : ∀ i e, e∈part i → e∈single (shape (relaxed large first matching) i) (restrict (chosen third) (some i)))
    (forward : C → K (relaxed large first matching) → Bool) :
    Served (relaxed large first matching) (chosen third) (edgeList (chosen matching)) cycles part forward :=
  selected_schedules (relaxed large first matching) (chosen third) (OrdinaryFactor.projection third)
    (edgeList (chosen matching)) (edgeList_strict _) ((projected_matching matching).nodup_iff.mpr (List.nodup_range n))
    cycles disjoint whole lengths qualify part sub forward

end OrdinaryHallCoordinatedSource
#print axioms OrdinaryHallCoordinatedSource.capacity
#print axioms OrdinaryHallCoordinatedSource.rounded_support
#print axioms OrdinaryHallCoordinatedSource.closed
#print axioms OrdinaryHallCoordinatedSource.request_capacity
#print axioms OrdinaryHallCoordinatedSource.source
#print axioms OrdinaryHallCoordinatedSource.from_matchings
