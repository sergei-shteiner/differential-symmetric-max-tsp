import OrdinaryPhysicalSquareRing
import OrdinarySquareRingAssembly

/-! Lift a closed square-ring coloring to actual city labels and assemble
three spanning linear forests, with the original multiplicities of every
internal and linking edge. -/
namespace OrdinaryPhysicalSquareAssembly
open OrdinaryPhysicalSquareRing OrdinarySquareRingTransitions OrdinaryColors PathSplice
open OrdinarySquarePortObstruction (partition physical)
open OrdinarySquareRingAssembly (Step assemble assemble_spec ringEdges linksFrom lastCity)
attribute [local instance 2000] instBEqOfDecidableEq
set_option maxHeartbeats 1300000

structure Tile where
  row : Row
  site : Nat → Nat

def nodes (b : Tile) := OrdinarySquarePortObstruction.cities.map b.site
def pin (b : Tile) := b.site b.row.incoming.val
def pout (b : Tile) := b.site b.row.outgoing.val
private def label (f : Nat→Nat) (e : Edge) := edge (f e.1) (f e.2)
def internal (b : Tile) := (physical b.row.profile).map (label b.site)

private def relabel (f : Nat→Nat) : Path Nat → Path Nat
  | .single i => .single (f i)
  | .chain a xs b => .chain (f a) (xs.map f) (f b)

private theorem label_edge (f : Nat→Nat) (a b : Nat) : label f (edge a b)=edge (f a) (f b) := by
  by_cases le : a≤b
  · simp [label,edge,Nat.min_eq_left le,Nat.max_eq_right le]
  · have ge : b ≤ a := by omega
    simp [label,edge,Nat.min_eq_right ge,Nat.max_eq_left ge,Nat.min_comm,Nat.max_comm]

private theorem label_spec (f : Nat→Nat) (p : Path Nat) :
    (relabel f p).vertices=p.vertices.map f ∧ (relabel f p).first=f p.first ∧
      (relabel f p).last=f p.last ∧ pathEdges (relabel f p)=(pathEdges p).map (label f) := by
  have aux (a b : Nat) (xs : List Nat) : walkEdges (f a) (xs.map f) (f b)=(walkEdges a xs b).map (label f) := by
    induction xs generalizing a with
    | nil => simp [walkEdges,label_edge]
    | cons h xs ih => simp [walkEdges,label_edge,ih]
  cases p <;> simp [Path.vertices,Path.first,Path.tail,Path.last,relabel,pathEdges,aux]

structure Painted where
  tile : Tile
  enter : Color
  leave : Color
  path : Color → Path Nat

def Good (p : Painted) :=
  (∀ c, (p.path c).vertices.Perm (nodes p.tile)) ∧
    (p.path p.enter).first=pin p.tile ∧ (p.path p.leave).last=pout p.tile ∧
    (pathEdges (p.path 0) ++ pathEdges (p.path 1) ++ pathEdges (p.path 2)).Perm (internal p.tile)

private def place (b : Tile) (paths : Color → Path Nat) (a z : Color) : Painted :=
  ⟨b,a,z,fun c => relabel b.site (OrdinarySquareRingAssembly.orient (paths c) b.row.incoming.val b.row.outgoing.val
    (decide (c=a)) (decide (c=z)))⟩

private theorem placed (b : Tile) (paths : Color → Path Nat) (a z : Color) (ok : Realizes b.row paths a z) :
    Good (place b paths a z) := by
  obtain ⟨part,left,right,distinct⟩ := ok
  obtain ⟨p0,p1,p2,bag⟩ := part
  have spans (c : Color) : (paths c).vertices.Perm OrdinarySquarePortObstruction.cities := by fin_cases c <;> assumption
  let oriented := fun c => OrdinarySquareRingAssembly.orient (paths c) b.row.incoming.val b.row.outgoing.val
    (decide (c=a)) (decide (c=z))
  have spec (c : Color) := OrdinarySquareRingAssembly.orient_spec (paths c) b.row.incoming.val b.row.outgoing.val
    (decide (c=a)) (decide (c=z))
    (by intro eq; obtain rfl := of_decide_eq_true eq; exact left.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm))
    (by intro eq; obtain rfl := of_decide_eq_true eq; exact right.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm))
    (by intro eq eq'; exact fun h => distinct ((of_decide_eq_true eq).symm.trans (of_decide_eq_true eq')) (Fin.ext h))
  have edges (c : Color) : (pathEdges ((place b paths a z).path c)).Perm ((pathEdges (paths c)).map (label b.site)) :=
    by
      change (pathEdges (relabel b.site (oriented c))).Perm _
      rw [(label_spec ..).2.2.2]; exact (spec c).2.2.2.map _
  refine ⟨fun c => ?_,?_,?_,?_⟩
  · rw [show (place b paths a z).path c=relabel b.site (oriented c) from rfl,(label_spec ..).1]
    exact ((spec c).2.2.1.trans (spans c)).map _
  · change (relabel b.site (oriented a)).first=b.site _
    rw [(label_spec ..).2.1]; exact congrArg b.site ((spec a).1 (by simp))
  · change (relabel b.site (oriented z)).last=b.site _
    rw [(label_spec ..).2.2.1]; exact congrArg b.site ((spec z).2.1 (by simp))
  · have merged := ((edges 0).append (edges 1)).append (edges 2)
    apply merged.trans
    simpa only [internal,List.map_append] using bag.map (label b.site)

def Linked : Color → List Painted → Color → Prop
  | a,[],z => a=z
  | a,p::ps,z => p.enter=a ∧ Linked p.leave ps z

private theorem lift_run {rows cs fs a z k} (run : Physical a rows cs fs z k)
    (bs : List Tile) (actual : bs.map Tile.row=rows) : ∃ ps : List Painted,
      ps.map Painted.tile=bs ∧ ps.map Painted.leave=cs ∧ Linked a ps z ∧ ∀ p∈ps, Good p := by
  induction run generalizing bs with
  | done =>
    have empty : bs=[] := List.map_eq_nil_iff.mp actual
    exact ⟨[],by simp [empty],rfl,rfl,by simp⟩
  | @step a b z r rs cs fs k paths localFit tail ih =>
    cases bs with
    | nil => contradiction
    | cons tile more =>
      obtain ⟨rt,rest⟩ := List.cons.inj actual
      subst r
      obtain ⟨ps,eb,ec,chain,good⟩ := ih more rest
      refine ⟨place tile paths a b::ps,by simp [place,eb],by simp [place,ec],⟨rfl,chain⟩,?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl|hs
      · exact placed _ _ _ _ localFit
      · exact good p hs

private theorem threaded (ps : List Painted) (a z : Color) (h : Linked a ps z) :
    ps.map Painted.enter ++ [z] = a :: ps.map Painted.leave := by
  induction ps generalizing a with
  | nil => simp [Linked] at h; simp [h]
  | cons p ps ih => simp only [List.map_cons,List.cons_append,h.1,ih p.leave h.2]

private def picked {α : Type} (a c : Color) (x : α) : List α := if a=c then [x] else []
private def steps (ps : List Painted) (c : Color) : List Step := ps.map fun p => (decide (p.enter=c),p.path c)
def lastPort (v : Nat) : List Tile → Nat
  | [] => v
  | b::bs => lastPort (pout b) bs
def middle (v : Nat) : List Tile → List Edge
  | [] => []
  | b::bs => edge v (pin b)::middle (pout b) bs
private def coloredMiddle (c : Color) (v : Nat) : List Painted → List Edge
  | [] => []
  | p::ps => picked p.enter c (edge v (pin p.tile)) ++ coloredMiddle c (pout p.tile) ps

def ringLinks : List Tile → List Edge
  | [] => []
  | b::bs => edge (lastPort (pout b) bs) (pin b) :: middle (pout b) bs

private theorem routes (ps : List Painted) (c a z : Color) (v actual : Nat) (h : Linked a ps z)
    (good : ∀ p∈ps, Good p) (active : a=c → v=actual) :
    linksFrom v (steps ps c)=coloredMiddle c actual ps ∧
      (z=c → lastCity v (steps ps c)=lastPort actual (ps.map Painted.tile)) := by
  induction ps generalizing a v actual with
  | nil => exact ⟨rfl,fun equal => active ((show a=z from h).trans equal)⟩
  | cons p ps ih =>
    have g := good p (by simp)
    have next : p.leave=c → (p.path c).last=pout p.tile := fun eq => eq ▸ g.2.2.1
    obtain ⟨ed,last⟩ := ih p.leave (p.path c).last (pout p.tile) h.2 (fun q hq => good q (by simp [hq])) next
    refine ⟨?_,last⟩
    by_cases keep : p.enter=c
    · have input := active (h.1.symm.trans keep)
      have nextIn : (p.path c).first=pin p.tile := keep ▸ g.2.1
      simp only [steps,List.map_cons,linksFrom,decide_eq_true keep,if_true,coloredMiddle,picked,keep,input,nextIn]
      exact congrArg ([edge actual (pin p.tile)] ++ ·) ed
    · simpa only [steps,List.map_cons,linksFrom,decide_eq_false keep,Bool.false_eq_true,if_false,coloredMiddle,picked,keep,
          List.nil_append] using ed

private def forests (p : Painted) (ps : List Painted) (c : Color) :=
  assemble (p.path c) (steps ps c) (decide (p.enter=c))
private def inner (ps : List Painted) (c : Color) := ps.flatMap fun p => pathEdges (p.path c)
private def wrapEdge (p : Painted) (ps : List Painted) := edge (lastPort (pout p.tile) (ps.map Painted.tile)) (pin p.tile)

private theorem color_spec (p : Painted) (ps : List Painted) (chain : Linked p.leave ps p.enter)
    (good : ∀ q∈p::ps, Good q) (c : Color) (br : ∃ q∈p::ps,q.enter≠c) :
    (cities (forests p ps c)).Perm (((p::ps).map Painted.tile).flatMap nodes) ∧
    (classEdges (forests p ps c)).Perm (picked p.enter c (wrapEdge p ps) ++ inner (p::ps) c ++ coloredMiddle c (pout p.tile) ps) := by
  have blocked : decide (p.enter=c)=false ∨ ∃ e∈steps ps c,e.1=false := by
    obtain ⟨q,hq,miss⟩ := br
    rcases List.mem_cons.mp hq with rfl|inTail
    · exact Or.inl (decide_eq_false miss)
    · exact Or.inr ⟨_,List.mem_map.mpr ⟨q,inTail,rfl⟩,decide_eq_false miss⟩
  obtain ⟨cv,ed⟩ := assemble_spec (p.path c) (steps ps c) (decide (p.enter=c)) blocked
  have pm (xs : List Painted) (h : ∀ q∈xs, Good q) :
      (cities (xs.map fun q => q.path c)).Perm ((xs.map Painted.tile).flatMap nodes) := by
    induction xs with
    | nil => exact .nil
    | cons q qs ih => exact ((h q (by simp)).1 c).append (ih (fun u hu => h u (by simp [hu])))
  have mapped : (steps ps c).map Prod.snd = ps.map (fun q => q.path c) := by simp [steps,List.map_map,Function.comp_def]
  rw [mapped] at cv
  have g := good p (by simp)
  have tailGood := fun u (hu : u∈ps) => good u (by simp [hu])
  obtain ⟨mid,last⟩ := routes ps c p.leave p.enter (p.path c).last (pout p.tile) chain tailGood
    (fun eq => eq ▸ g.2.2.1)
  refine ⟨cv.trans (pm (p::ps) good),?_⟩
  apply ed.trans
  rw [ringEdges,mid,mapped]
  have equal : classEdges (p.path c::ps.map (fun q => q.path c)) = inner (p::ps) c := by simp [classEdges,inner,List.flatMap_map,Function.comp_def]
  rw [equal]
  by_cases onEdge : p.enter=c
  · have first : (p.path c).first=pin p.tile := onEdge ▸ g.2.1
    simp [picked,wrapEdge,onEdge,last onEdge,first]
  · simp [picked,onEdge]

private theorem share (a : Color) (pair e : Edge) :
    (picked a 0 pair).count e + (picked a 1 pair).count e + (picked a 2 pair).count e = [pair].count e := by
  fin_cases a <;> simp [picked]

private theorem inner_counts (ps : List Painted) (good : ∀ q∈ps, Good q) (e : Edge) :
    (inner ps 0).count e + (inner ps 1).count e + (inner ps 2).count e =
      ((ps.map Painted.tile).flatMap internal).count e := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have here := (good p (by simp)).2.2.2.count_eq e
    have later := ih (fun q hq => good q (by simp [hq]))
    simp only [List.count_append] at here
    simp only [List.map_cons,inner,List.flatMap_cons,List.count_append] at later ⊢
    omega

private theorem middle_counts (v : Nat) (ps : List Painted) (e : Edge) :
    (coloredMiddle 0 v ps).count e + (coloredMiddle 1 v ps).count e + (coloredMiddle 2 v ps).count e =
      (middle v (ps.map Painted.tile)).count e := by
  induction ps generalizing v with
  | nil => rfl
  | cons p ps ih =>
    have here := share p.enter (edge v (pin p.tile)) e
    have later := ih (pout p.tile)
    simp only [coloredMiddle,List.map_cons,middle,List.count_append,List.count_cons,List.count_nil,Nat.zero_add] at here ⊢
    omega

private theorem physical_bag (p : Painted) (ps : List Painted) (good : ∀ q∈p::ps, Good q)
    (chain : Linked p.leave ps p.enter) (br : ∀ c : Color, ∃ q∈p::ps, q.enter≠c) :
    (classEdges (forests p ps 0) ++ classEdges (forests p ps 1) ++ classEdges (forests p ps 2)).Perm
      ((((p::ps).map Painted.tile).flatMap internal) ++ ringLinks ((p::ps).map Painted.tile)) := by
  apply List.perm_iff_count.mpr
  intro e
  have one (c : Color) := (color_spec p ps chain good c (br c)).2.count_eq e
  have h0 := one 0
  have h1 := one 1
  have h2 := one 2
  have join := share p.enter (wrapEdge p ps) e
  have inn := inner_counts (p::ps) good e
  have mid := middle_counts (pout p.tile) ps e
  simp only [List.count_append] at h0 h1 h2 ⊢
  simp only [wrapEdge,List.count_cons,List.count_nil,Nat.zero_add] at join
  simp only [List.map_cons,ringLinks,List.count_cons] at inn ⊢
  unfold wrapEdge at h0 h1 h2
  omega

/-- At least two switchable squares suffice for three actual spanning
forests on the specified city labels. The three forests together partition
all nine copies per square and precisely the given cycle of links, with
parallel copies counted separately. The labels can be arbitrary; simplicity
is supplied by the single input condition that the tiles have no repeated
city in their concatenated lists of corners. -/
theorem spanning_forests (bs : List Tile) (unique : (bs.flatMap nodes).Nodup)
    (ok : ∀ b∈bs, admissible b.row) (two : 2≤switchCount (bs.map Tile.row)) :
    ∃ F : Color → Forest,
      (∀ c, (cities (F c)).Perm (bs.flatMap nodes) ∧ (cities (F c)).Nodup) ∧
      (classEdges (F 0) ++ classEdges (F 1) ++ classEdges (F 2)).Perm
        (bs.flatMap internal ++ ringLinks bs) := by
  have allowed (r : Row) (hr : r∈bs.map Tile.row) : admissible r := by
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hr; exact ok b hb
  obtain ⟨a,cs,fs,k,run,positive⟩ := (physical_ring_iff _ allowed).mpr two
  obtain ⟨colored,tiles,linkColors,connected,localFits⟩ := lift_run run bs rfl
  have sameColors : (colored.map Painted.enter).Perm (colored.map Painted.leave) := by
    have pm : (a::colored.map Painted.enter).Perm (colored.map Painted.enter ++ [a]) :=
      List.perm_append_comm (l₁:=[a]) (l₂:=colored.map Painted.enter)
    rw [threaded colored a a connected] at pm
    exact List.Perm.cons_inv pm
  have missing (c : Color) : ∃ q∈colored, q.enter≠c := by
    obtain ⟨b,hb,diff⟩ := breaks run positive c
    have onLeft := sameColors.mem_iff.mpr (linkColors ▸ hb)
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp onLeft
    exact ⟨q,hq,eq ▸ diff⟩
  cases colored with
  | nil => obtain ⟨_,none,_⟩ := missing 0; contradiction
  | cons p ps =>
    have chain : Linked p.leave ps p.enter := by rw [connected.1]; exact connected.2
    refine ⟨forests p ps,fun c => ?_,?_⟩
    · have pm := (color_spec p ps chain localFits c (missing c)).1
      rw [tiles] at pm
      exact ⟨pm,pm.nodup_iff.mpr unique⟩
    · simpa only [tiles] using physical_bag p ps localFits chain missing

end OrdinaryPhysicalSquareAssembly
#print axioms OrdinaryPhysicalSquareAssembly.spanning_forests
