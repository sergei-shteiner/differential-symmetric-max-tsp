import OrdinaryPhysicalSquareAssembly
import OrdinarySquareRingRepair

/-! Minimum permitted side flips, lifted to the actual labeled tiles. Each
turn puts one copy of the old side 01 into the first graph and takes one
old side 23 out. The complementary chosen-side bag records precisely the
opposite change on the second graph. -/
namespace OrdinarySquareRingRepairTiles
open OrdinaryPhysicalSquareRing OrdinaryPhysicalSquareAssembly OrdinarySquareRingRepair
open OrdinarySquareRingTransitions OrdinaryColors PathSplice
open OrdinarySquarePortObstruction (physical)
attribute [local instance 2000] instBEqOfDecidableEq
set_option maxHeartbeats 1400000

abbrev Input := Tile × Bool
def mark (i : Input) : Mark := (i.1.row,i.2)
structure Decision where
  input : Input
  flipped : Bool

private def half (i : Nat) := (i+2)%4
def turned (b : Tile) : Tile := ⟨turn b.row,b.site ∘ half⟩
def result (d : Decision) := if d.flipped then turned d.input.1 else d.input.1
def side01 (b : Tile) := edge (b.site 0) (b.site 1)
def side23 (b : Tile) := edge (b.site 2) (b.site 3)

/-- One bookkeeping term per original tile, in the original coordinates. -/
def complementary (d : Decision) := if d.flipped then side23 d.input.1 else side01 d.input.1

def decisions : Nat → List Input → List Decision
  | _, [] => []
  | 0, i::is => ⟨i,false⟩ :: decisions 0 is
  | k+1, i::is => if unlocked (mark i) then ⟨i,true⟩ :: decisions k is
                  else ⟨i,false⟩ :: decisions (k+1) is

def flips (ds : List Decision) := (ds.filter Decision.flipped).length
def need (is : List Input) := 2-initial (is.map mark)
def selected (is : List Input) := decisions (need is) is

private theorem avail_cons (i : Input) (is : List Input) :
    available ((i::is).map mark)=available (is.map mark)+(if unlocked (mark i) then 1 else 0) := by
  cases h : unlocked (mark i) <;> simp [available,h]

/-- The selected physical rows project to exactly the existing row repair,
retaining all input records and their permission bits in the original order. -/
theorem decisions_spec (is : List Input) (k : Nat) (room : k≤available (is.map mark)) :
    let ds := decisions k is
    ds.map Decision.input=is ∧ (ds.map result).map Tile.row=repair k (is.map mark) ∧ flips ds=k ∧
      ∀ d∈ds, d.flipped=true → d.input.2=true ∧ rigid d.input.1.row=true := by
  induction is generalizing k with
  | nil =>
    have zero : k=0 := by simpa [available] using room
    subst k; simp [decisions,repair,flips]
  | cons i is ih =>
    rw [avail_cons] at room
    cases k with
    | zero =>
      obtain ⟨orig,rr,num,legal⟩ := ih 0 (Nat.zero_le _)
      refine ⟨congrArg (List.cons i) orig,congrArg (List.cons i.1.row) rr,?_,?_⟩
      · exact num
      · intro d hd flipped
        rcases List.mem_cons.mp hd with rfl|hs
        · contradiction
        · exact legal d hs flipped
    | succ k =>
      cases h : unlocked (mark i) with
      | false =>
        simp only [h,Bool.false_eq_true,if_false,Nat.add_zero] at room
        obtain ⟨orig,rr,num,legal⟩ := ih (k+1) room
        simp only [decisions,h,Bool.false_eq_true,if_false,List.map_cons,repair]
        refine ⟨congrArg (List.cons i) orig,congrArg (List.cons i.1.row) rr,?_,?_⟩
        · exact num
        · intro d hd flipped
          rcases List.mem_cons.mp hd with rfl|hs
          · contradiction
          · exact legal d hs flipped
      | true =>
        have remaining : k≤available (is.map mark) := by simpa [h] using room
        obtain ⟨orig,rr,num,legal⟩ := ih k remaining
        have permitted : i.2=true ∧ rigid i.1.row=true := by simpa [unlocked,mark] using h
        simp only [decisions,h,if_true,List.map_cons,repair]
        refine ⟨congrArg (List.cons i) orig,congrArg (List.cons (turn i.1.row)) rr,?_,?_⟩
        · exact congrArg Nat.succ num
        · intro d hd flipped
          rcases List.mem_cons.mp hd with rfl|hs
          · exact permitted
          · exact legal d hs flipped

private def transport (site : Nat→Nat) (e : Edge) := edge (site e.1) (site e.2)
private theorem image (f : Nat→Nat) (a b : Nat) : transport f (edge a b)=edge (f a) (f b) := by
  by_cases le : a≤b
  · simp [transport,edge,Nat.min_eq_left le,Nat.max_eq_right le]
  · have ge : b ≤ a := by omega
    simp [transport,edge,Nat.min_eq_right ge,Nat.max_eq_left ge,Nat.min_comm,Nat.max_comm]

private theorem raw_internal (b : Tile) : internal b = (physical b.row.profile).map (transport b.site) := rfl

theorem flip_ports (b : Tile) (rig : rigid b.row=true) :
    pin (turned b)=pin b ∧ pout (turned b)=pout b := by
  have spec := turn_spec b.row rig
  exact ⟨congrArg b.site spec.2.2.1, congrArg b.site spec.2.2.2.1⟩

theorem flip_nodes (b : Tile) : (nodes (turned b)).Perm (nodes b) := by
  have eq : (OrdinarySquarePortObstruction.cities.map half).Perm OrdinarySquarePortObstruction.cities := by decide
  simpa only [nodes,turned,List.map_map] using eq.map b.site

/-- The city-level change is an equality of edge bags after putting back
the removed 23. This form is valid even when cities elsewhere repeat. -/
theorem flip_copies (b : Tile) (rig : rigid b.row=true) :
    (internal (turned b) ++ [side23 b]).Perm (internal b ++ [side01 b]) := by
  have profile : b.row.profile=7 := (Bool.and_eq_true_iff.mp rig).1 |> of_decide_eq_true
  have normalized : (((physical 7).map (transport half)) ++ [edge 2 3]).Perm (physical 7 ++ [edge 0 1]) := by decide
  have actual := normalized.map (transport b.site)
  simp only [List.map_append,List.map_map,List.map_cons,List.map_nil,image] at actual
  rw [raw_internal,raw_internal,profile]
  change ((physical 7).map (transport (b.site ∘ half)) ++ [side23 b]).Perm _
  have f : transport b.site ∘ transport half = transport (b.site ∘ half) := by
    funext e
    exact image b.site _ _
  rw [f] at actual
  exact actual

private theorem per_tile (d : Decision) (ok : d.flipped=true → rigid d.input.1.row=true) :
    (nodes (result d)).Perm (nodes d.input.1) ∧ pin (result d)=pin d.input.1 ∧ pout (result d)=pout d.input.1 ∧
    (internal (result d) ++ [complementary d]).Perm (internal d.input.1 ++ [side01 d.input.1]) := by
  cases h : d.flipped with
  | false => simp [result,complementary,h]
  | true =>
    have rig := ok h
    simpa [result,complementary,h] using And.intro (flip_nodes d.input.1)
      (And.intro (flip_ports d.input.1 rig).1 (And.intro (flip_ports d.input.1 rig).2 (flip_copies d.input.1 rig)))

def originals (ds : List Decision) := ds.map fun d => d.input.1

/-- Preserve every port and every connector, in order, and transfer exactly
the chosen side copy in the opposite direction. -/
theorem bookkeeping (ds : List Decision) (ok : ∀ d∈ds, d.flipped=true → rigid d.input.1.row=true) :
    ((ds.map result).flatMap nodes).Perm ((originals ds).flatMap nodes) ∧
    ringLinks (ds.map result)=ringLinks (originals ds) ∧
    (((ds.map result).flatMap internal) ++ ds.map complementary).Perm
      (((originals ds).flatMap internal) ++ (originals ds).map side01) := by
  have ports (ls : List Decision) (hs : ∀ d∈ls, d.flipped=true → rigid d.input.1.row=true) (v : Nat) :
      lastPort v (ls.map result)=lastPort v (originals ls) ∧ middle v (ls.map result)=middle v (originals ls) := by
    induction ls generalizing v with
    | nil => exact ⟨rfl,rfl⟩
    | cons d ls ih =>
      have localRow := per_tile d (hs d (by simp))
      have tail := ih (fun q hq => hs q (by simp [hq])) (pout d.input.1)
      simp only [List.map_cons,originals,lastPort,middle,localRow.2.1,localRow.2.2.1] at tail ⊢
      exact ⟨tail.1,congrArg (List.cons _) tail.2⟩
  induction ds with
  | nil => exact ⟨.nil,rfl,.nil⟩
  | cons d ds ih =>
    have rest := fun q (hq : q∈ds) => ok q (by simp [hq])
    obtain ⟨nodesTail,_,bagTail⟩ := ih rest
    obtain ⟨nodesHead,inHead,outHead,bagHead⟩ := per_tile d (ok d (by simp))
    have equal := ports ds rest (pout d.input.1)
    refine ⟨nodesHead.append nodesTail,?_,?_⟩
    · simp only [List.map_cons,originals,ringLinks,inHead,outHead] at equal ⊢
      rw [equal.1,equal.2]
    · apply List.perm_iff_count.mpr
      intro e
      have head := bagHead.count_eq e
      have tail := bagTail.count_eq e
      simp only [List.map_cons,List.flatMap_cons,originals,List.count_cons,List.count_nil,Nat.zero_add,List.count_append] at head tail ⊢
      omega

/-- A plan having actual flip bits, as distinct from the original permission bits. -/
def action (d : Decision) : Tile × Bool := (d.input.1,d.flipped)
def applied (c : Tile × Bool) := if c.2 then turned c.1 else c.1
def selectedSide (c : Tile × Bool) := if c.2 then side23 c.1 else side01 c.1
def leftEdges (F : Color → Forest) := classEdges (F 0) ++ classEdges (F 1) ++ classEdges (F 2)

/-- The chosen complementary side is allowed as a single bag entry for
every original tile, also on rows where no repair is needed. The theorem
does not assert that a given instance of the second graph contains these
entries or that its remaining copies are two-colorable. -/
def Accounts (old new : List Tile) (paid : List Edge) (F : Color → Forest) :=
  (∀ c, (cities (F c)).Perm (old.flatMap nodes) ∧ (cities (F c)).Nodup) ∧
  (leftEdges F).Perm (new.flatMap internal ++ ringLinks old) ∧
  (leftEdges F ++ paid).Perm (old.flatMap internal ++ ringLinks old ++ old.map side01)

/-- The action projection exposes the same tiles, repairs, and complementary sides as the decision records. -/
theorem projected (ds : List Decision) :
    (ds.map action).map Prod.fst=originals ds ∧ (ds.map action).map applied=ds.map result ∧
    (ds.map action).map selectedSide=ds.map complementary := by
  induction ds with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons d ds ih => exact ⟨congrArg (List.cons _) ih.1,congrArg (List.cons _) ih.2.1,congrArg (List.cons _) ih.2.2⟩

private def record (c : Tile × Bool) : Decision := ⟨(c.1,true),c.2⟩

/-- Apply any actual flip pattern. The output uses the very same labeled
ring links in their original order, and the total first-plus-complementary
multiset of internal copies is unchanged. -/
theorem arbitrary_bookkeeping (cs : List (Tile × Bool)) (legal : ∀ c∈cs, c.2=true → rigid c.1.row=true) :
    ((cs.map applied).flatMap nodes).Perm ((cs.map Prod.fst).flatMap nodes) ∧
    ringLinks (cs.map applied)=ringLinks (cs.map Prod.fst) ∧
    (((cs.map applied).flatMap internal) ++ cs.map selectedSide).Perm
      (((cs.map Prod.fst).flatMap internal) ++ (cs.map Prod.fst).map side01) := by
  have data := bookkeeping (cs.map record) (by
    intro d hd yes; obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hd; exact legal c hc yes)
  simpa only [originals,List.map_map,Function.comp_def,record,result,applied,complementary,selectedSide] using data

/-- A caller may use any flip pattern, including choices supplied by the
second graph. No minimality or particular selection order is required. -/
theorem arbitrary (cs : List (Tile × Bool)) (unique : ((cs.map Prod.fst).flatMap nodes).Nodup)
    (ok : ∀ c∈cs,admissible c.1.row) (legal : ∀ c∈cs,c.2=true → rigid c.1.row=true)
    (two : 2≤switchCount ((cs.map applied).map Tile.row)) :
    ∃ F : Color → Forest, Accounts (cs.map Prod.fst) (cs.map applied) (cs.map selectedSide) F := by
  obtain ⟨nv,wires,balanced⟩ := arbitrary_bookkeeping cs legal
  have corrected (b : Tile) (hb : b∈cs.map applied) : admissible b.row := by
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
    cases bit : c.2 with
    | false => simpa [applied,bit] using ok c hc
    | true => simpa [applied,turned,bit] using (turn_spec c.1.row (legal c hc bit)).1
  obtain ⟨F,span,left⟩ := spanning_forests (cs.map applied) (nv.nodup_iff.mpr unique) corrected two
  rw [wires] at left
  refine ⟨F,fun c => ⟨(span c).1.trans nv,(span c).2⟩,left,?_⟩
  apply List.perm_iff_count.mpr
  intro e
  have eq := balanced.count_eq e
  have ll := left.count_eq e
  change (leftEdges F).count e=_ at ll
  simp only [List.count_append] at eq ll ⊢
  omega

/-- The deterministic ordered physical plan attains the optimal number of
permitted changes. Its chosen links, side copies and three spanning path
forests are in the original city coordinates. -/
theorem minimum_tiles (is : List Input) (unique : ((is.map Prod.fst).flatMap nodes).Nodup)
    (ok : ∀ i∈is,admissible i.1.row) (enough : 2≤initial (is.map mark)+available (is.map mark)) :
    let ds := selected is
    ds.map Decision.input=is ∧ flips ds=need is ∧
    (∀ d∈ds, d.flipped=true → d.input.2=true ∧ rigid d.input.1.row=true) ∧
    ringLinks (ds.map result)=ringLinks (is.map Prod.fst) ∧
    (∃ F : Color → Forest, Accounts (is.map Prod.fst) (ds.map result) (ds.map complementary) F) ∧
    ∀ out j, Plan (is.map mark) out j → Colorable out → flips ds≤j := by
  let ds := selected is
  have fit (r : Mark) (hr : r∈is.map mark) : admissible r.1 := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr; exact ok i hi
  obtain ⟨plan,color,minimal⟩ := (minimum (is.map mark) fit).2 enough
  obtain ⟨orig,rows,num,permissions⟩ := decisions_spec is (need is) (by unfold need; omega)
  change ds.map Decision.input=is at orig
  change (ds.map result).map Tile.row=repair (need is) (is.map mark) at rows
  change flips ds=need is at num
  change ∀ d∈ds, d.flipped=true → d.input.2=true ∧ rigid d.input.1.row=true at permissions
  have origTiles : originals ds=is.map Prod.fst := by
    rw [←orig,List.map_map]; rfl
  have valid (d : Decision) (hd : d∈ds) : admissible d.input.1.row := by
    exact ok d.input (orig ▸ List.mem_map.mpr ⟨d,hd,rfl⟩)
  have legal (d : Decision) (hd : d∈ds) (yes : d.flipped=true) := (permissions d hd yes).2
  obtain ⟨_,wires,_⟩ := bookkeeping ds legal
  rw [origTiles] at wires
  have equal := projected ds
  have supply : 2≤switchCount ((ds.map action).map applied |>.map Tile.row) := by
    rw [equal.2.1,rows]
    exact (physical_ring_iff _ ((plan_spec plan).2.2 fit)).mp color
  obtain ⟨F,parts⟩ := arbitrary (ds.map action) (by rwa [equal.1,origTiles])
    (by intro c hc; obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc; exact valid d hd)
    (by intro c hc yes; obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc; exact legal d hd yes) supply
  rw [equal.1,equal.2.1,equal.2.2,origTiles] at parts
  exact ⟨orig,num,permissions,wires,⟨F,parts⟩,fun out j proper col => num ▸ minimal out j proper col⟩

end OrdinarySquareRingRepairTiles
#print axioms OrdinarySquareRingRepairTiles.decisions_spec
#print axioms OrdinarySquareRingRepairTiles.flip_copies
#print axioms OrdinarySquareRingRepairTiles.arbitrary_bookkeeping
#print axioms OrdinarySquareRingRepairTiles.arbitrary
#print axioms OrdinarySquareRingRepairTiles.minimum_tiles
