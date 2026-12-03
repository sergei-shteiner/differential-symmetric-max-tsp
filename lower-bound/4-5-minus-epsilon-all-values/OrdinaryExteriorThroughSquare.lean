import OrdinaryExteriorThroughTriangle

/-! A tight four-city block with the two diagonals selected by the initial
matching has two full copies of K4. For any three additional distinct sides,
five Hamilton paths realize all 15 copies, with one path exposing any two
specified cities. The table enumerates the twenty choices of the extra sides. -/
namespace OrdinaryExteriorThroughSquare
open OrdinaryColors OrdinaryTightRainbowRequests OrdinarySourceTightPacking
  OrdinarySourceTightSets OrdinarySourceForestDensity OrdinaryUncoveredRimAlgorithm
  OrdinaryChordThreeCutAlgorithm OrdinaryTwoColors PathSplice TourAlgorithm Finset
open OrdinaryExteriorThroughPorts (pins pin_mem)
open OrdinaryUncoveredRimSource (innerBag)
attribute [local instance 2000] instBEqOfDecidableEq
set_option maxHeartbeats 1500000
abbrev City := Fin 4
abbrev Side := Fin 6
private abbrev Quad := City × City × City × City
private def sides : Side → City × City := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
private def walks : Fin 12 → Quad :=
  ![(0,1,2,3),(0,1,3,2),(0,2,1,3),(0,2,3,1),(0,3,1,2),(0,3,2,1),(1,0,2,3),(1,0,3,2),(1,2,0,3),(1,3,0,2),(2,0,1,3),(2,1,0,3)]
private def triples : Fin 20 → List Side :=
  ![[0,1,2],[0,1,3],[0,1,4],[0,1,5],[0,2,3],[0,2,4],[0,2,5],[0,3,4],[0,3,5],[0,4,5],[1,2,3],[1,2,4],[1,2,5],[1,3,4],[1,3,5],[1,4,5],[2,3,4],[2,3,5],[2,4,5],[3,4,5]]
private def solution : Fin 20 → Fin 5 → Fin 12 :=
  ![![3,6,9,11,11],![3,0,8,10,11],![3,0,9,10,11],![3,0,6,9,11],![3,0,9,11,11],![3,1,9,11,11],![3,0,7,9,11],![3,0,4,10,11],![3,0,0,9,11],![3,0,1,9,11],![3,0,8,9,11],![3,0,9,9,11],![3,0,7,8,9],![3,0,2,9,11],![3,0,0,8,9],![3,0,0,9,9],![3,0,4,9,11],![5,0,0,9,9],![5,0,1,9,9],![3,0,0,4,9]]
private def idSide : City → City → Side := ![![0,0,1,2],![0,0,3,4],![1,3,0,5],![2,4,5,0]]

def label (v : City → Nat) (s : Side) := edge (v (sides s).1) (v (sides s).2)

def stock (v : City → Nat) (extra : List Side) :=
  (List.finRange 6 ++ List.finRange 6 ++ extra).map (label v)

private def visits (j : Fin 12) := let (a,b,c,d) := walks j; [a,b,c,d]
private def steps (j : Fin 12) := let (a,b,c,d) := walks j; [idSide a b,idSide b c,idSide c d]
private def lift (v : City → Nat) (j : Fin 12) : Path Nat :=
  let (a,b,c,d) := walks j; .chain (v a) [v b,v c] (v d)

private theorem translate (v : City → Nat) (j : Fin 12) :
    (lift v j).vertices=(visits j).map v ∧ pathEdges (lift v j)=(steps j).map (label v) := by
  have edge_id (a b : City) (ne : a≠b) : label v (idSide a b)=edge (v a) (v b) := by
    have orientation := (by decide : ∀a b : City, a≠b → sides (idSide a b)=(a,b) ∨ sides (idSide a b)=(b,a)) a b ne
    rcases orientation with asc|desc
    · simp [label,asc]
    · simp [label,desc,edge,Nat.min_comm,Nat.max_comm]
  have distinct := (by decide : ∀j : Fin 12, let (a,b,c,d) := walks j; a≠b ∧ b≠c ∧ c≠d) j
  obtain ⟨a,b,c,d,eq⟩ : ∃a b c d,walks j=(a,b,c,d) := ⟨_,_,_,_,rfl⟩
  rw [eq] at distinct
  change a≠b ∧ b≠c ∧ c≠d at distinct
  simp [lift,steps,visits,eq,pathEdges,walkEdges,Path.vertices,Path.first,Path.tail,
    edge_id _ _ distinct.1,edge_id _ _ distinct.2.1,edge_id _ _ distinct.2.2]

private theorem certificates : ∀k : Fin 20,
    (((List.finRange 5).flatMap (fun i => steps (solution k i))).Perm
      (List.finRange 6 ++ List.finRange 6 ++ triples k)) ∧
    (visits (solution k 0)).head?=some 0 ∧ (visits (solution k 0)).getLast?=some 1 := by decide

private theorem represented (es : List Side) (nd : es.Nodup) (len : es.length=3) :
    ∃ k : Fin 20, es.Perm (triples k) := by
  rcases es with _|⟨a,_|⟨b,_|⟨c,_|⟨d,xs⟩⟩⟩⟩ <;> simp only [List.length_cons,List.length_nil] at len
  all_goals try omega
  exact (by decide : ∀a b c : Side,[a,b,c].Nodup → ∃k : Fin 20,[a,b,c].Perm (triples k)) a b c nd

/-- The extra three side numbers use the order 01, 02, 03, 12, 13, 23.
Cities 0 and 1 designate the requested endpoints, in either cyclic position. -/
theorem five_paths (v : City → Nat) (extra : List Side) (nd : extra.Nodup) (three : extra.length=3) (i₀ : Fin 5) :
    ∃ f : Fin 5 → Path Nat, (∀i,(f i).vertices.Perm ((List.finRange 4).map v)) ∧
      (((List.finRange 5).flatMap (fun i => pathEdges (f i))).Perm (stock v extra)) ∧
      endpoint (v 0) (f i₀) ∧ endpoint (v 1) (f i₀) := by
  obtain ⟨k,same⟩ := represented extra nd three
  let perm := Equiv.swap i₀ 0
  let ix := fun i => solution k (perm i)
  let f := fun i => lift v (ix i)
  have reorder : ((List.finRange 5).map perm).Perm (List.finRange 5) := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map perm.injective) (List.nodup_finRange _)).mpr
    intro i; simp [perm.surjective i]
  have good := certificates k
  have tag : ((List.finRange 5).flatMap (fun i => steps (ix i))).Perm
      (List.finRange 6 ++ List.finRange 6 ++ extra) := by
    have rotate := reorder.flatMap_right (fun i => steps (solution k i))
    rw [List.flatMap_map] at rotate
    exact (rotate.trans good.1).trans (same.symm.append_left _)
  have core (j : Fin 12) : (visits j).Perm (List.finRange 4) := (by decide : ∀j : Fin 12, (visits j).Perm (List.finRange 4)) j
  refine ⟨f,fun i => (translate v (ix i)).1 ▸ (core (ix i)).map v,?_,?_⟩
  · have bill := tag.map (label v)
    rw [List.map_flatMap] at bill
    have split (i : Fin 5) : pathEdges (f i)=(steps (ix i)).map (label v) := (translate v _).2
    simpa only [stock,split] using bill
  · have atZero : ix i₀=solution k 0 := by simp [ix,perm]
    have first (j : Fin 12) (eq : (visits j).head?=some 0) : (lift v j).first=v 0 := by
      fin_cases j <;> first | rfl | contradiction
    have last (j : Fin 12) (eq : (visits j).getLast?=some 1) : (lift v j).last=v 1 := by
      fin_cases j <;> first | rfl | contradiction
    change endpoint _ (lift v (ix i₀)) ∧ endpoint _ (lift v (ix i₀))
    rw [atZero]; exact ⟨.inl (first _ good.2.1).symm,.inr (last _ good.2.2).symm⟩

/-- Feed the exact five paths to the actual local solver. Only one color
can request attachments, and both designated cities may be requested in it. -/
theorem canPay {n : Nat} (cs : List (List (Fin n))) (H : List Edge) (w : Weights) (ext : Palette)
    (U : Finset (Fin n)) (v : City → Nat) (span : ((List.finRange 4).map v).Perm (towns U))
    (extra : List Side) (nd : extra.Nodup) (three : extra.length=3)
    (copies : (innerBag H U).Perm (stock v extra)) (i₀ : Fin 5)
    (requests : ∀i,∀q∈pins U (ext i),i=i₀ ∧ (q=v 0 ∨ q=v 1)) : CanPay cs H w ext U := by
  obtain ⟨f,covers,bill,p₀,p₁⟩ := five_paths v extra nd three i₀
  have good : OrdinaryTightKiteSearch.Good U H ext f := by
    refine ⟨fun i => (covers i).trans span,bill.trans copies.symm,?_⟩
    intro i e he q hq endp
    obtain ⟨rfl,h|h⟩ := requests i q ((pin_mem ..).mpr ⟨hq,e,he,endp⟩)
    · exact h ▸ p₀
    · exact h ▸ p₁
  have eq := copies.length_eq
  have sz := span.length_eq
  simp only [stock,List.length_map,List.length_append,List.length_finRange,three] at eq
  simp only [List.length_map,List.length_finRange,towns,Finset.length_sort] at sz
  have tight : tightBlock H U := by
    refine ⟨by omega,by omega,?_⟩
    change (innerBag H U).length=5*(U.card-1); omega
  let picked := OrdinaryTightKiteSearch.row U H ext
  have checked := OrdinaryTightKiteSearch.spec U H ext ⟨f,good⟩
  refine ⟨picked,⟨checked.1,(total_perm (fun e : Edge => w e.1 e.2) checked.2.1).symm.le,checked.2.2⟩,?_⟩
  intro i; apply List.mem_cons.mpr; left
  change picked i=OrdinaryChordCreditAlgorithm.row cs H w ext U i
  rw [OrdinaryChordCreditAlgorithm.row,if_pos tight]

/-- Concentrate the local price on the side joining the two requested cities. -/
def sidePrice (u v : Nat) : Int := if edge u v=(0,1) then 1 else 0

open private decode roundtrip from OrdinaryTightKiteSearch in
private theorem saturated_bound (p : Path Nat) (span : p.vertices.Perm [0,1,2,3]) :
    edgeWeight sidePrice (pathEdges p)≤1 ∧
      (endpoint 0 p → endpoint 1 p → edgeWeight sidePrice (pathEdges p)=0) := by
  have atOrder : ∀l∈([0,1,2,3] : List Nat).permutations',
      edgeWeight sidePrice (pathEdges (decode l))≤1 ∧
      (endpoint 0 (decode l) → endpoint 1 (decode l) → edgeWeight sidePrice (pathEdges (decode l))=0) := by decide
  simpa only [roundtrip] using atOrder p.vertices (List.mem_permutations'.mpr span)

/-- Five copies of the expensive side cannot be covered if its two
ends are the required endpoints of one spanning path. -/
theorem saturated_impossible {n : Nat} (cs : List (List (Fin n))) (H : List Edge) (ext : Palette)
    (U : Finset (Fin n)) (span : towns U=[0,1,2,3]) (i₀ : Fin 5)
    (ports : 0∈pins U (ext i₀) ∧ 1∈pins U (ext i₀)) (cost : 5≤edgeWeight sidePrice (innerBag H U)) :
    ¬CanPay cs H sidePrice ext U := by
  rintro ⟨f,ok,_⟩
  have cap (i : Fin 5) : edgeWeight sidePrice (pathEdges (f i))≤(if i=i₀ then 0 else 1 : Int) := by
    have bound := saturated_bound (f i) (span ▸ ok.1 i)
    by_cases same : i=i₀
    · subst i; rw [if_pos rfl]
      have ends (v : Nat) (mem : v∈pins U (ext i₀)) : endpoint v (f i₀) := by
        obtain ⟨label,e,he,ep⟩ := (pin_mem _ _ _).mp mem
        exact ok.2.2 i₀ e he v label ep
      exact (bound.2 (ends 0 ports.1) (ends 1 ports.2)).le
    · simpa only [if_neg same] using bound.1
  have total_cap (ls : List (Fin 5)) : edgeWeight sidePrice (ls.flatMap (fun i => pathEdges (f i)))≤
      (ls.map (fun i=>if i=i₀ then (0:Int) else 1)).sum := by
    induction ls with
    | nil => exact le_rfl
    | cons i ls ih =>
      rw [List.flatMap_cons,show ∀a b,edgeWeight sidePrice (a++b)=edgeWeight sidePrice a+edgeWeight sidePrice b from total_append _]
      exact add_le_add (cap i) ih
  have total := total_cap (List.finRange 5)
  have four : ((List.finRange 5).map (fun i=>if i=i₀ then (0:Int) else 1)).sum=4 :=
    (by decide : ∀j : Fin 5,((List.finRange 5).map (fun i=>if i=j then (0:Int) else 1)).sum=4) i₀
  rw [four] at total
  change edgeWeight sidePrice (OrdinaryTightKiteSearch.fullBag f)≤4 at total
  have bill := ok.2.1; omega

/-- The selected halves satisfy the square gadget with outside degree
one at corners 0 and 1, and zero at corners 2 and 3. Either balanced
rounding retains the whole 01 edge (index zero). -/
private def outBit (p : Nat) := decide (p∈([0,1,4,5,9,11] : List Nat))
private def squareState : OrdinaryCoverGadgets.State :=
  ⟨outBit,fun _=>false,fun p=> !outBit p,fun v=> decide (v=2 ∨ v=3)⟩

theorem local_state : OrdinaryCoverGadgets.check .square squareState=true ∧
    ((OrdinaryCoverGadgets.groups .square).map (OrdinaryCoverGadgets.count outBit))=[1,1,2,2] ∧
    let X := OrdinaryCoverGraph.pick .square squareState
    OrdinaryCoverDecode.whole .square X=[0,2] ∧
    OrdinaryBalancedRounding.roundedPart .square X true=[4] ∧ OrdinaryBalancedRounding.roundedPart .square X false=[5] := by decide

end OrdinaryExteriorThroughSquare
#print axioms OrdinaryExteriorThroughSquare.five_paths
#print axioms OrdinaryExteriorThroughSquare.canPay

#print axioms OrdinaryExteriorThroughSquare.saturated_impossible
#print axioms OrdinaryExteriorThroughSquare.local_state
