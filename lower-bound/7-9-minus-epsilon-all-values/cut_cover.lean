import cut_paths
import cut_reciprocal
import cover_repair

namespace CutCover
open CutDistribution CutPaths PathSplice CoverRepair
variable {V : Type}

def cycleGroups (c : LongCycle V) := groupSizes (nodes c).length
def groups : List (LongCycle V) → List Size
  | [] => []
  | c::cs => cycleGroups c ++ groups cs

theorem cycle_width (c : LongCycle V) : totalWidth (cycleGroups c) = (nodes c).length := by
  apply grouping_exact
  have := c.long
  simp only [nodes,List.length_cons]
  omega

private theorem width_app (as bs : List Size) :
    totalWidth (as ++ bs) = totalWidth as + totalWidth bs := by
  induction as with
  | nil => simp [totalWidth]
  | cons a as ih =>
    change width a + totalWidth (as ++ bs) = (width a + totalWidth as) + totalWidth bs
    rw [ih,Nat.add_assoc]

theorem groups_width (cs : List (LongCycle V)) : totalWidth (groups cs) = (allNodes cs).length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [groups,width_app,cycle_width,ih,allNodes]

def splitWorld (as bs : List Size) : Sample (as ++ bs) → Sample as × Sample bs :=
  match as with
  | [] => fun z => ((),z)
  | _::xs => fun z =>
      let rest := splitWorld xs bs z.2
      ((z.1,rest.1),rest.2)

theorem world_supported (as bs : List Size) (z : Sample (as ++ bs)) (hs : supported (as ++ bs) z) :
    supported as (splitWorld as bs z).1 ∧ supported bs (splitWorld as bs z).2 := by
  induction as with
  | nil => exact ⟨True.intro,hs⟩
  | cons a as ih =>
    obtain ⟨h1,h2,hr⟩ := hs
    obtain ⟨hl,hb⟩ := ih z.2 hr
    exact ⟨⟨h1,h2,hl⟩,hb⟩

theorem world_cuts (as bs : List Size) (z : Sample (as ++ bs)) :
    cuts (as ++ bs) z = cuts as (splitWorld as bs z).1 + cuts bs (splitWorld as bs z).2 := by
  induction as with
  | nil => simp [splitWorld,cuts]
  | cons a as ih =>
    simp [splitWorld,cuts,ih,Nat.add_assoc]

theorem read_left (bs : List Size) {as : List Size} (p : Slot as) (z : Sample (as++bs)) :
    readSlot (appendSlots bs p) z = readSlot p (splitWorld as bs z).1 := by
  induction p with
  | here g gs pos => rfl
  | there g p ih => exact ih z.2

theorem read_right (as : List Size) {bs : List Size} (p : Slot bs) (z : Sample (as++bs)) :
    readSlot (prependSlots as p) z = readSlot p (splitWorld as bs z).2 := by
  induction as with
  | nil => rfl
  | cons g as ih => exact ih z.2

def circleSlots (c : LongCycle V) (w : V → V → Nat) :
    List (Slot (cycleGroups c) × Nat) :=
  (allSlots (cycleGroups c)).zip (incomingRewards w (lastOf c.first c.rest) (nodes c))

def weightedSlots (w : V → V → Nat) :
    (cs : List (LongCycle V)) → List (Slot (groups cs) × Nat)
  | [] => []
  | c::cs =>
    ((circleSlots c w).map (fun e => (appendSlots (groups cs) e.1,e.2))) ++
    ((weightedSlots w cs).map (fun e => (prependSlots (cycleGroups c) e.1,e.2)))

private theorem kept_app {gs : List Size} (a b : List (Slot gs × Nat)) (z : Sample gs) :
    retained (a++b) z = retained a z + retained b z := by
  induction a with
  | nil => simp [retained]
  | cons e a ih =>
    change _ + retained (a++b) z = (_ + retained a z) + _
    rw [ih,Nat.add_assoc]

private theorem left_kept (as bs : List Size) (es : List (Slot as × Nat)) (z : Sample (as++bs)) :
    retained (es.map (fun e => (appendSlots bs e.1,e.2))) z = retained es (splitWorld as bs z).1 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change e.2 * (1-readSlot (appendSlots bs e.1) z) +
      retained (es.map (fun f => (appendSlots bs f.1,f.2))) z =
      e.2 * (1-readSlot e.1 (splitWorld as bs z).1) + retained es (splitWorld as bs z).1
    rw [read_left,ih]

private theorem right_kept (as bs : List Size) (es : List (Slot bs × Nat)) (z : Sample (as++bs)) :
    retained (es.map (fun e => (prependSlots as e.1,e.2))) z = retained es (splitWorld as bs z).2 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change e.2 * (1-readSlot (prependSlots as e.1) z) +
      retained (es.map (fun f => (prependSlots as f.1,f.2))) z =
      e.2 * (1-readSlot e.1 (splitWorld as bs z).2) + retained es (splitWorld as bs z).2
    rw [read_right,ih]

theorem weighted_circle_split (w : V → V → Nat) (c : LongCycle V) (cs : List (LongCycle V))
    (z : Sample (groups (c::cs))) :
    retained (weightedSlots w (c::cs)) z =
      retained (circleSlots c w) (splitWorld (cycleGroups c) (groups cs) z).1 +
      retained (weightedSlots w cs) (splitWorld (cycleGroups c) (groups cs) z).2 := by
  change retained (_ ++ _) z = _
  rw [kept_app,left_kept,right_kept]

def painted : (cs : List (LongCycle V)) → Sample (groups cs) → List (List (Stop V))
  | [], _ => []
  | c::cs, z =>
    let u := splitWorld (cycleGroups c) (groups cs) z
    tagCities (flattenBits (cycleGroups c) u.1) (nodes c) :: painted cs u.2

/-- One sample on all groups of the physical input cover produces one
    simultaneous forest. The weights in the independent random cut sampler
    are those of the actual edges, not separate cost parameters. -/
theorem extracted (cs : List (LongCycle V)) (z : Sample (groups cs)) (hs : supported (groups cs) z) :
    ∃ ps : List (Path V), (cities ps).Perm (allNodes cs) ∧ ps.length = cuts (groups cs) z ∧
      (∀ p ∈ ps, p.vertices.length ≤ 13) ∧
      (∀ w : V → V → Nat, insides (fun a b => (w a b : Int)) ps = (retained (weightedSlots w cs) z : Int)) ∧
      (∀ s : V → Int, endSum s ps = ((painted cs z).map (fun rows => cycleCost (endEdge s) rows)).sum) := by
  induction cs with
  | nil => exact ⟨[], .nil, rfl, fun p h => False.elim (List.not_mem_nil p h), fun _ => rfl, fun _ => rfl⟩
  | cons c cs ih =>
    let as := cycleGroups c
    let bs := groups cs
    let u := splitWorld as bs z
    obtain ⟨s1,s2⟩ := world_supported as bs z hs
    have len : (nodes c).length = totalWidth as := (cycle_width c).symm
    obtain ⟨head,pre,post,anchor,_,_,perm,n1,short1,r1,e1⟩ :=
      sampled_bounded_forest as u.1 s1 (nodes c) len (by simp [nodes])
    obtain ⟨tail,pt,n2,short2,r2,e2⟩ := ih u.2 s2
    refine ⟨head++tail, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [cities, allNodes, List.flatMap_append] using perm.append pt
    · rw [List.length_append,n1,n2]
      exact (world_cuts as bs z).symm
    · intro p hp
      exact (List.mem_append.mp hp).elim (short1 p) (short2 p)
    · intro w
      have physical := physical_retained as u.1 w c.first c.rest len
      have h : insides (fun a b => (w a b : Int)) head = (retained (circleSlots c w) u.1 : Int) :=
        (r1 _).trans physical.symm
      rw [CutPaths.insides_append,h,r2,weighted_circle_split,Int.natCast_add]
    · intro s
      change endSum s (head++tail) =
        cycleCost (endEdge s) (tagCities (flattenBits as u.1) (nodes c)) +
        ((painted cs u.2).map (fun rows => cycleCost (endEdge s) rows)).sum
      rw [CutPaths.endSum_append,e1,e2]

private theorem prices_length (w : V → V → Nat) (a : V) (xs : List V) :
    (incomingRewards w a xs).length = xs.length := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp [incomingRewards,ih]

private theorem zip_right_sum {A : Type} (xs : List A) (ys : List Nat) (eq : xs.length=ys.length) :
    ((xs.zip ys).map Prod.snd).sum = ys.sum := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at eq
    | cons y ys =>
      change y + ((xs.zip ys).map Prod.snd).sum = y + ys.sum
      rw [ih ys (by simpa using eq)]

private theorem incoming_walk (w : V → V → Nat) (a b : V) (xs : List V) :
    walk (fun x y => (w x y : Int)) a xs b =
      ((incomingRewards w a xs).sum : Int) + (w (lastOf a xs) b : Int) := by
  induction xs generalizing a with
  | nil => simp [walk,incomingRewards,lastOf]
  | cons x xs ih => simp [walk,incomingRewards,lastOf,ih,Int.add_assoc]

theorem circle_reward (c : LongCycle V) (w : V → V → Nat) :
    (totalEdgeReward (circleSlots c w) : Int) = cycleCost (fun a b => (w a b : Int)) (nodes c) := by
  have same : (allSlots (cycleGroups c)).length =
      (incomingRewards w (lastOf c.first c.rest) (nodes c)).length := by
    rw [slots_length, cycle_width, prices_length]
  unfold totalEdgeReward circleSlots
  rw [zip_right_sum _ _ same]
  change ((w (lastOf c.first c.rest) c.first + (incomingRewards w c.first c.rest).sum : Nat) : Int) =
    walk _ c.first c.rest c.first
  rw [incoming_walk, Int.natCast_add, Int.add_comm]

private theorem prices_embed {as bs : List Size} (f : Slot as → Slot bs) (es : List (Slot as × Nat)) :
    totalEdgeReward (es.map (fun e => (f e.1,e.2))) = totalEdgeReward es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change e.2 + totalEdgeReward (es.map (fun pair => (f pair.1,pair.2))) = _
    rw [ih]
    rfl

private theorem prices_app {gs : List Size} (a b : List (Slot gs × Nat)) :
    totalEdgeReward (a++b) = totalEdgeReward a + totalEdgeReward b := by
  induction a with
  | nil => simp [totalEdgeReward]
  | cons e a ih =>
    change e.2 + totalEdgeReward (a++b) = (e.2 + totalEdgeReward a) + _
    rw [ih,Nat.add_assoc]

theorem whole_reward (w : V → V → Nat) (cs : List (LongCycle V)) :
    (totalEdgeReward (weightedSlots w cs) : Int) =
      edgeSum (fun a b => (w a b : Int)) (allEdges cs) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change (totalEdgeReward (_++_) : Int) =
      edgeSum (fun a b => (w a b : Int)) (edges c.first c.rest c.first ++ allEdges cs)
    rw [prices_app,prices_embed,prices_embed,Int.natCast_add,ih,circle_reward,sum_append,edges_walk]
    rfl

/-- The cut witness of the numerical averaging theorem now uses the actual
    vertices, the actual common group product and the reward on these same
    vertices. The far-edge interface is the remaining input for the joining
    step. All statements here use one cut state and one physical forest. -/
theorem cut_averaging_on_cover (cs : List (LongCycle V)) (large : 21 ≤ (allNodes cs).length)
    (w : V → V → Nat) (far : List (FarEdge (groups cs))) :
    let n := (allNodes cs).length
    let K := unitDen (groups cs)
    let W := (edgeSum (fun a b => (w a b : Int)) (allEdges cs)).toNat
    ∃ (z : Sample (groups cs)) (ps : List (Path V)),
      supported (groups cs) z ∧ (cities ps).Perm (allNodes cs) ∧ ps.length = cuts (groups cs) z ∧
      (∀ p ∈ ps, p.vertices.length ≤ 13) ∧
      (∀ s : V → Int, endSum s ps = ((painted cs z).map (fun rows => cycleCost (endEdge s) rows)).sum) ∧
      K * (3*(n+12)*W + 2*farWeight far) ≤
        (4*(n+12)) * (K * (insides (fun a b => (w a b : Int)) ps).toNat + 2 * farUnits far z) := by
  intro n K W
  have size := groups_width cs
  obtain ⟨z,support,value⟩ := cut_witness (groups cs) (size ▸ large) (weightedSlots w cs) far
  obtain ⟨ps,perm,num,short,score,ends⟩ := extracted cs z support
  refine ⟨z,ps,support,perm,num,short,ends,?_⟩
  have qw : W = totalEdgeReward (weightedSlots w cs) := by
    unfold W
    rw [←whole_reward]
    rfl
  have inside := score w
  rw [qw,inside]
  simpa only [n,K,scoreUnits,size] using value

end CutCover
