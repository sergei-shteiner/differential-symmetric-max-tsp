import OrdinaryChordLocalReserve
import OrdinaryUncoveredRimSource

/-! Opening the rim at two prescribed cities. The path follows the first
arc, crosses to the far end of the second, and returns along that arc to
the second prescribed city. The two cuts may be adjacent. -/
namespace OrdinaryExteriorPortPaths
open OrdinaryColors OrdinaryGlobalForests OrdinaryTwoColors CappedShortLayers PathSplice TourAlgorithm
open private scanCuts from OrdinaryGlobalForests
open private decode roundtrip from OrdinaryTightKiteSearch
open private pathLen from OrdinaryChordLocalReserve
attribute [local instance 2000] instBEqOfDecidableEq

private def arc (a : Nat) : List Nat → Path Nat
  | [] => .single a
  | b::bs => join (.single a) (arc b bs)

private theorem arc_vertices (a : Nat) (xs : List Nat) : (arc a xs).vertices=a::xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons b bs ih => rw [arc,join_vertices,ih]; rfl

private theorem arc_first (a : Nat) (xs : List Nat) : (arc a xs).first=a := by
  cases xs with | nil => rfl | cons b bs => exact join_first ..

private def turns (u : Nat) (pre : List Nat) : List Nat → List (Path Nat)
  | [] => []
  | v::post => join (arc u pre) (arc v post).reverse :: turns u (pre++[v]) post

/-- One ordinary rim path for each first city, then one path per second
city. The directed start/end order is preserved. -/
def menu (r : List Nat) : List (Path Nat) := (cuts r).flatMap (fun g => g.path :: turns g.start [] (g.middle++[g.stop]))

private theorem turn_mem (u v : Nat) (pre xs ys : List Nat) :
    join (arc u (pre++xs)) (arc v ys).reverse ∈ turns u pre (xs++v::ys) := by
  induction xs generalizing pre with
  | nil => simp [turns]
  | cons x xs ih => exact List.mem_cons_of_mem _ (by simpa only [List.append_assoc,List.singleton_append] using ih (pre++[x]))

private theorem starts (r : List Nat) (len : 2≤r.length) (u : Nat) (h : u∈r) : ∃g∈cuts r,g.start=u := by
  have st (z a : Nat) (pre xs : List Nat) : (scanCuts z a pre xs).map Gap.start=xs++[z] := by
    induction xs generalizing a pre with
    | nil => rfl
    | cons b bs ih => simp only [scanCuts,List.map_cons,ih,List.cons_append]
  rcases r with _|⟨z,_|⟨a,xs⟩⟩
  · simp at len
  · simp at len
  · have tagged : u∈(cuts (z::a::xs)).map Gap.start := by
      change u∈a::(scanCuts z a [] xs).map Gap.start
      rw [st]; simpa [or_comm,or_left_comm,or_assoc] using h
    exact List.mem_map.mp tagged

private theorem at_cut (r : List Nat) (g : Gap) (hg : g∈cuts r) :
    g.path∈menu r ∧ (pathEdges g.path).Subperm (circuit r) :=
  ⟨List.mem_flatMap.mpr ⟨g,hg,.head _⟩,((List.Sublist.refl _).cons _).subperm.trans (cuts_spec hg).2.subperm⟩

/-- The retained edge occurrences certify the bound even with repeated
weights or coincident values on the new connector. -/
theorem two_structure (r : List Nat) (len : 2≤r.length) (u v : Nat) (hu : u∈r) (hv : v∈r) (ne : u≠v) :
    ∃p∈menu r,p.vertices.Perm r ∧ p.first=u ∧ p.last=v ∧ ∃keep : List Edge,
      keep.length=r.length-2 ∧ keep.Subperm (circuit r) ∧ keep.Subperm (pathEdges p) := by
  obtain ⟨g,hg,gu⟩ := starts r len u hu
  have base := (cuts_spec hg).1
  have here := base.mem_iff.mpr hv
  change v∈g.start::(g.middle++[g.stop]) at here
  have inside := (List.mem_cons.mp here).resolve_left (fun eq => ne (eq.trans gu).symm)
  obtain ⟨xs,ys,split⟩ := List.append_of_mem inside
  let A := arc u xs; let B := arc v ys
  let P := join A B.reverse
  have straight : join A B=g.path := by
    have vv : (join A B).vertices=g.path.vertices := by
      change _=g.start::(g.middle++[g.stop])
      rw [join_vertices,arc_vertices,arc_vertices,split,gu]; rfl
    simpa only [roundtrip] using congrArg decode vv
  have menuP : P∈menu r := by
    apply List.mem_flatMap.mpr
    refine ⟨g,hg,List.mem_cons_of_mem _ ?_⟩
    rw [gu,split]; exact turn_mem u v [] xs ys
  have span : P.vertices.Perm r := by
    apply List.Perm.trans _ base
    rw [←straight]; change (join A B.reverse).vertices.Perm (join A B).vertices
    rw [join_vertices,join_vertices,reverse_vertices]
    exact List.Perm.append_left _ (List.reverse_perm _)
  let keep := pathEdges A++pathEdges B
  have old : keep.Subperm (pathEdges (join A B)) := by
    rw [pathEdges_join]; exact (((List.Sublist.refl _).cons _).append_left _).subperm
  have actual : keep.Subperm (pathEdges P) := by
    apply List.subperm_ext_iff.mpr
    intro e _
    simp only [keep,P,pathEdges_join,pathEdges_reverse,List.count_append,List.count_reverse,List.count_cons]
    omega
  have k : keep.length=r.length-2 := by
    have aa := pathLen A; have bb := pathLen B
    have size := base.length_eq
    rw [←straight,join_vertices,List.length_append] at size
    simp only [keep,List.length_append]; omega
  exact ⟨P,menuP,span,(join_first ..).trans (arc_first ..),
    (join_last ..).trans ((reverse_last B).trans (arc_first ..)),keep,k,
    (straight ▸ old).trans (at_cut r g hg).2,actual⟩

private theorem floor_weight (xs : List Edge) (w : Weights) (b : Int) (floor : ∀e∈xs,b≤w e.1 e.2) :
    b*(xs.length:Int)≤edgeWeight w xs := by
  induction xs with
  | nil => simp [edgeWeight,total]
  | cons e xs ih =>
    have he := floor e (.head _)
    have hr := ih (fun f hf => floor f (.tail _ hf))
    change b*((e::xs).length:Int)≤w e.1 e.2+edgeWeight w xs
    simp only [List.length_cons,Nat.cast_succ,mul_add,mul_one]; omega

theorem two (r : List Nat) (len : 2≤r.length) (u v : Nat) (hu : u∈r) (hv : v∈r) (ne : u≠v)
    (w : Weights) (b : Int) (nn : ∀x y,0≤w x y) (floor : ∀e∈circuit r,b≤w e.1 e.2) :
    ∃p∈menu r,p.vertices.Perm r ∧ p.first=u ∧ p.last=v ∧ b*((r.length-2:Nat):Int)≤edgeWeight w (pathEdges p) := by
  obtain ⟨p,hp,span,h1,h2,ks,size,old,new⟩ := two_structure r len u v hu hv ne
  have price := (floor_weight ks w b (fun e he => floor e (old.subset he))).trans (OrdinaryUncoveredRimSource.weight_mono w nn new)
  exact ⟨p,hp,span,h1,h2,size ▸ price⟩

theorem one (r : List Nat) (len : 2≤r.length) (u : Nat) (hu : u∈r)
    (w : Weights) (b : Int) (floor : ∀e∈circuit r,b≤w e.1 e.2) :
    ∃p∈menu r,p.vertices.Perm r ∧ p.first=u ∧ b*((r.length-1:Nat):Int)≤edgeWeight w (pathEdges p) := by
  obtain ⟨g,hg,gu⟩ := starts r len u hu
  obtain ⟨mem,sub⟩ := at_cut r g hg
  have span := (cuts_spec hg).1
  have size := (pathLen g.path).trans span.length_eq
  have exactLen : (pathEdges g.path).length=r.length-1 := by omega
  exact ⟨g.path,mem,span,gu,exactLen ▸ floor_weight _ w b (fun e he => floor e (sub.subset he))⟩

theorem zero (r : List Nat) (len : 2≤r.length) (w : Weights) (b : Int) (floor : ∀e∈circuit r,b≤w e.1 e.2) :
    ∃p∈menu r,p.vertices.Perm r ∧ b*((r.length-1:Nat):Int)≤edgeWeight w (pathEdges p) := by
  rcases r with _|⟨u,us⟩
  · simp at len
  · obtain ⟨p,hp,sp,_,bd⟩ := one _ len u (.head _) w b floor; exact ⟨p,hp,sp,bd⟩

/-- Exact number of generated paths, counting candidate occurrences. -/
theorem menu_length (r : List Nat) (len : 2≤r.length) : (menu r).length=r.length*r.length := by
  have tlen (u : Nat) (pre xs : List Nat) : (turns u pre xs).length=xs.length := by
    induction xs generalizing pre with
    | nil => rfl
    | cons v xs ih => simp only [turns,List.length_cons,ih]
  let row (g : Gap) := g.path::turns g.start [] (g.middle++[g.stop])
  have rows (ls : List Gap) (sub : ls⊆cuts r) : (ls.flatMap row).length=ls.length*r.length := by
    induction ls with
    | nil => simp
    | cons g gs ih =>
      have size := (cuts_spec (sub (.head _))).1.length_eq
      change (g.start::(g.middle++[g.stop])).length=r.length at size
      have hd : (row g).length=r.length := by simpa only [row,List.length_cons,tlen] using size
      have tail := ih (fun _ hm => sub (.tail _ hm))
      simp only [List.flatMap_cons,List.length_append,hd,tail,List.length_cons,Nat.succ_mul,Nat.add_comm r.length]
  have circleLen : (circuit r).length=r.length := by simpa using OrdinaryColors.cover_length [r]
  have size := congrArg List.length (OrdinaryUncoveredRimPaths.cuts_keys r len)
  simp only [List.length_map,circleLen] at size
  have tot := rows (cuts r) (fun _ hm => hm)
  rw [size] at tot; exact tot

end OrdinaryExteriorPortPaths
#print axioms OrdinaryExteriorPortPaths.two_structure
#print axioms OrdinaryExteriorPortPaths.two
#print axioms OrdinaryExteriorPortPaths.one
#print axioms OrdinaryExteriorPortPaths.zero

#print axioms OrdinaryExteriorPortPaths.menu_length
