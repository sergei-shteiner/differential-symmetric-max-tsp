import OrdinaryTwoColors
import Mathlib.Data.Multiset.Basic

/-! A simultaneous switch for closed networks of the Section 9 square
configuration. Within each square the matching is ab, cd. The two exterior
systems connect d to a and b to a, respectively. Their successor permutations
may be different. Each is supplied as cycles of at least two blocks. -/
namespace OrdinarySquareRing
open OrdinaryColors OrdinaryTwoColors PathSplice CappedShortLayers

structure Square where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

structure Ring where
  first : Square
  middle : List Square
  last : Square

def Ring.blocks (r : Ring) := r.first :: (r.middle ++ [r.last])

private abbrev Bag (α : Type) := Multiset α
private def bag {α β : Type} (f : α → Bag β) : List α → Bag β
  | [] => 0
  | a::xs => f a + bag f xs

private theorem bag_add {α β : Type} (f g : α → Bag β) (xs : List α) :
    bag (fun x => f x + g x) xs = bag f xs + bag g xs := by
  induction xs with
  | nil => simp [bag]
  | cons a xs ih => simp only [bag,ih]; ac_rfl

private theorem bag_append {α β : Type} (f : α → Bag β) (xs ys : List α) :
    bag f (xs++ys) = bag f xs + bag f ys := by
  induction xs with
  | nil => simp [bag]
  | cons a xs ih => simp [bag,ih,add_assoc]

private theorem bag_perm {α β : Type} (f : α → Bag β) {xs ys : List α}
    (p : xs.Perm ys) : bag f xs = bag f ys := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [bag,ih]
  | swap => simp [bag,add_left_comm]
  | trans _ _ l r => exact l.trans r

private theorem coe_cons {α : Type} (x : α) (xs : List α) :
    (↑(x::xs) : Bag α) = {x} + ↑xs := rfl

private def nodes (p : Path Nat) : Bag Nat := ↑p.vertices
private def edges (p : Path Nat) : Bag Edge := ↑(pathEdges p)
private def wire (u v : Nat) : Bag Edge := {edge u v}
private def flipwire (u v : Nat) : wire u v = wire v u := by
  simp [wire,edge,Nat.min_comm,Nat.max_comm]

private theorem join_nodes (p q : Path Nat) :
    nodes (join p q) = nodes p + nodes q := by simp [nodes,join_vertices]
private theorem join_edges (p q : Path Nat) :
    edges (join p q) = edges p + wire p.last q.first + edges q := by
  unfold edges wire
  rw [pathEdges_join, ←Multiset.coe_add, coe_cons, add_assoc]

private def long (p : Path Nat) (f : Square → Path Nat) : List Square → Path Nat → Path Nat
  | [],q => join p q
  | i::xs,q => join p (long (f i) f xs q)

private theorem long_first (p f xs q) : (long p f xs q).first = p.first := by
  cases xs <;> simp [long,join_first]

private def gaps (u v : Square → Nat) (z : Nat) : List Square → Nat → Bag Edge
  | [],a => wire z a
  | i::xs,a => wire z (v i) + gaps u v (u i) xs a

private theorem long_nodes (p f xs q) :
    nodes (long p f xs q) = nodes p + bag (fun i => nodes (f i)) xs + nodes q := by
  induction xs generalizing p with
  | nil => simp [long,join_nodes,bag]
  | cons i xs ih => simp only [long,join_nodes,ih,bag]; ac_rfl

private theorem long_edges (p f xs q) :
    edges (long p f xs q) = edges p + bag (fun i => edges (f i)) xs + edges q +
      gaps (fun i => (f i).last) (fun i => (f i).first) p.last xs q.first := by
  induction xs generalizing p with
  | nil => simp only [long,join_edges,gaps,bag,add_zero]; ac_rfl
  | cons i xs ih => simp only [long,join_edges,long_first,ih,gaps,bag]; ac_rfl

private def straight (s : Square) : Path Nat := .chain s.a [s.b,s.c] s.d
private def bent (s : Square) : Path Nat := .chain s.c [s.d,s.a] s.b
private def front (s : Square) : Path Nat := .chain s.a [] s.b
private def back (s : Square) : Path Nat := .chain s.c [] s.d

def towns (s : Square) := [s.a,s.b,s.c,s.d]
def rim (s : Square) := [edge s.a s.b,edge s.b s.c,edge s.c s.d,edge s.a s.d]
def mates (s : Square) := [edge s.a s.b,edge s.c s.d]

/-- On the d-to-a cycles, one color traverses the open ring, one traverses
its wraparound arc, and one stays within each square. -/
def firstThree (r : Ring) : Forest × Forest × Forest :=
  ([long (straight r.first) straight r.middle (straight r.last)],
   join (straight r.last) (straight r.first) :: r.middle.map straight,
   r.blocks.map bent)

def diagonals (s : Square) := [edge s.a s.c,edge s.b s.d]

/-- Which pair of half-edges is rounded up in one square. -/
def rounded (diagonal : Square → Bool) (s : Square) :=
  if diagonal s then diagonals s else mates s

private def headPath (diagonal : Bool) (s : Square) : Path Nat :=
  if diagonal then .chain s.c [s.a,s.d] s.b else bent s

private def openPath (diagonal : Bool) (s : Square) : Path Nat :=
  if diagonal then .chain s.a [s.c,s.d] s.b else front s

private def wrapPath (diagonal : Bool) (s : Square) : Path Nat :=
  if diagonal then .chain s.d [s.a] s.b else bent s

private def openRest (diagonal : Bool) (s : Square) : Forest :=
  if diagonal then [] else [back s]

private def wrapRest (diagonal : Bool) (s : Square) : Forest :=
  if diagonal then [.single s.c] else []

/-- On the b-to-a cycles, one color traverses the open ring and the other
uses the closing link. Local paths depend on the pair of rounded half-edges. -/
def lastTwo (diagonal : Square → Bool) (r : Ring) : Forest × Forest :=
  let openAt := fun s => openPath (diagonal s) s
  let wrapAt := fun s => wrapPath (diagonal s) s
  let openExtra := fun s => openRest (diagonal s) s
  let wrapExtra := fun s => wrapRest (diagonal s) s
  (long (headPath (diagonal r.first) r.first) openAt r.middle (openAt r.last) ::
     (r.middle.flatMap openExtra ++ openExtra r.last),
   join (wrapAt r.last) (front r.first) :: back r.first ::
     (r.middle.flatMap (fun s => wrapAt s :: wrapExtra s) ++ wrapExtra r.last))

def links (u : Square → Nat) (r : Ring) : List Edge :=
  let rec go (x : Nat) : List Square → List Edge
    | [] => [edge x r.last.a,edge (u r.last) r.first.a]
    | i::xs => edge x i.a :: go (u i) xs
  go (u r.first) r.middle

private def node (s : Square) : Bag Nat := ↑(towns s)
private def ab (s : Square) := wire s.a s.b
private def bc (s : Square) := wire s.b s.c
private def cd (s : Square) := wire s.c s.d
private def ad (s : Square) := wire s.a s.d
private def lineBag (s : Square) := ab s + bc s + cd s
private def bendBag (s : Square) := ab s + ad s + cd s
private def frontNodes (s : Square) : Bag Nat := ↑[s.a,s.b]
private def backNodes (s : Square) : Bag Nat := ↑[s.c,s.d]
private def ringLinks (u : Square → Nat) (r : Ring) :=
  gaps u Square.a (u r.first) r.middle r.last.a + wire (u r.last) r.first.a

private theorem links_eq (u : Square → Nat) (r : Ring) : (↑(links u r) : Bag Edge) = ringLinks u r := by
  change (↑(links.go u r (u r.first) r.middle) : Bag Edge) = _
  unfold ringLinks
  generalize u r.first = x
  generalize r.middle = xs
  induction xs generalizing x with
  | nil => simp [links.go,gaps,wire,coe_cons]
  | cons i xs ih => simp [links.go,gaps,ih,coe_cons,wire,add_assoc]

private theorem basics (s : Square) :
    nodes (straight s) = node s ∧ nodes (bent s) = node s ∧
    nodes (front s) = frontNodes s ∧ nodes (back s) = backNodes s ∧
    frontNodes s + backNodes s = node s ∧
    edges (straight s) = lineBag s ∧ edges (bent s) = bendBag s ∧
    edges (front s) = ab s ∧ edges (back s) = cd s := by
  repeat' apply And.intro
  · rfl
  · change ({s.c} + {s.d} + {s.a} + {s.b} : Bag Nat) = {s.a} + {s.b} + {s.c} + {s.d}
    ac_rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · change cd s + wire s.d s.a + ab s = ab s + ad s + cd s
    rw [flipwire s.d s.a]
    unfold ad
    ac_rfl
  · rfl
  · rfl

private theorem Vstraight (s : Square) : nodes (straight s) = node s := (basics s).1
private theorem Vbent (s : Square) : nodes (bent s) = node s := (basics s).2.1
private theorem Vfront (s : Square) : nodes (front s) = frontNodes s := (basics s).2.2.1
private theorem Vback (s : Square) : nodes (back s) = backNodes s := (basics s).2.2.2.1
private theorem Vpair (s : Square) : frontNodes s + backNodes s = node s := (basics s).2.2.2.2.1
private theorem Estraight (s : Square) : edges (straight s) = lineBag s := (basics s).2.2.2.2.2.1
private theorem Ebent (s : Square) : edges (bent s) = bendBag s := (basics s).2.2.2.2.2.2.1
private theorem Efront (s : Square) : edges (front s) = ab s := (basics s).2.2.2.2.2.2.2.1
private theorem Eback (s : Square) : edges (back s) = cd s := (basics s).2.2.2.2.2.2.2.2

private theorem bag_map {α β γ : Type} (f : α → Bag β) (g : γ → α) (xs : List γ) :
    bag f (xs.map g) = bag (fun i => f (g i)) xs := by induction xs <;> simp_all [bag]

private def colors1 (s : Square) := lineBag s + lineBag s + bendBag s

private theorem color1_mid (xs : List Square) : bag colors1 xs = bag lineBag xs + bag lineBag xs + bag bendBag xs := by
  change bag (fun s => lineBag s + lineBag s + bendBag s) xs = _
  rw [bag_add,bag_add]

private theorem family1 (r : Ring) :
    let (a,b,c) := firstThree r
    (bag nodes a = bag node r.blocks ∧ bag nodes b = bag node r.blocks ∧
     bag nodes c = bag node r.blocks) ∧
     bag edges a + bag edges b + bag edges c = bag colors1 r.blocks + ringLinks Square.d r := by
  simp only [firstThree,Ring.blocks,List.map_cons,List.map_append,
    List.map_nil,bag,bag_append,bag_map,long_nodes,long_edges,join_nodes,join_edges,
    color1_mid,colors1,bag_add,ringLinks,Vstraight,Vbent,Estraight,Ebent, List.nil_append,add_zero,zero_add]
  repeat' constructor
  all_goals ac_rfl

private theorem bag_flat {α β γ : Type} (f : α → Bag β) (g : γ → List α) (xs : List γ) :
    bag f (xs.flatMap g) = bag (fun i => bag f (g i)) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.flatMap_cons,bag_append,ih,bag]

private theorem flat_bag {α β : Type} (f : α → List β) (xs : List α) :
    (↑(xs.flatMap f) : Bag β) = bag (fun x => ↑(f x)) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.flatMap_cons,←Multiset.coe_add,ih,bag]

private def wanted (sel : Square → Bool) (s : Square) : Bag Edge :=
  ab s + ad s + cd s + ↑(rounded sel s)

private theorem local_paths (sel : Square → Bool) (s : Square) :
    let h := headPath (sel s) s
    let o := openPath (sel s) s
    let w := wrapPath (sel s) s
    let x := openRest (sel s) s
    let y := wrapRest (sel s) s
    nodes h = node s ∧ nodes o + bag nodes x = node s ∧ nodes w + bag nodes y = node s ∧
    edges h + ab s + cd s = wanted sel s ∧
    edges o + bag edges x + edges w + bag edges y = wanted sel s ∧
    h.last=s.b ∧ o.first=s.a ∧ o.last=s.b ∧ w.last=s.b := by
  dsimp only
  cases h : sel s with
  | false =>
    simp only [headPath,openPath,wrapPath,openRest,wrapRest,wanted,rounded,h,if_false,Bool.false_eq_true,
      bag,add_zero,Vbent,Vfront,Vback,Vpair,Ebent,Efront,Eback,true_and]
    change (bendBag s + ab s + cd s = ab s + ad s + cd s + (ab s + cd s)) ∧
      (ab s + cd s + bendBag s = ab s + ad s + cd s + (ab s + cd s)) ∧ _
    unfold bendBag
    repeat' constructor
    all_goals ac_rfl
  | true =>
    simp only [headPath,openPath,wrapPath,openRest,wrapRest,wanted,rounded,h,if_true,
      bag,add_zero]
    repeat' apply And.intro
    · change ({s.c}+{s.a}+{s.d}+{s.b} : Bag Nat) = {s.a}+{s.b}+{s.c}+{s.d}
      ac_rfl
    · change ({s.a}+{s.c}+{s.d}+{s.b} : Bag Nat) = {s.a}+{s.b}+{s.c}+{s.d}
      ac_rfl
    · change ({s.d}+{s.a}+{s.b}+{s.c} : Bag Nat) = {s.a}+{s.b}+{s.c}+{s.d}
      ac_rfl
    · change wire s.c s.a + ad s + wire s.d s.b + ab s + cd s =
        ab s + ad s + cd s + (wire s.a s.c + wire s.b s.d)
      rw [flipwire s.c s.a,flipwire s.d s.b]; ac_rfl
    · change (wire s.a s.c + cd s + wire s.d s.b) + (wire s.d s.a + ab s) + 0 =
        ab s + ad s + cd s + (wire s.a s.c + wire s.b s.d)
      rw [flipwire s.d s.b,flipwire s.d s.a,add_zero]; unfold ad; ac_rfl
    all_goals rfl

private theorem family2 (sel : Square → Bool) (r : Ring) :
    let (a,b) := lastTwo sel r
    (bag nodes a = bag node r.blocks ∧ bag nodes b = bag node r.blocks) ∧
     bag edges a + bag edges b = bag (wanted sel) r.blocks + ringLinks Square.b r := by
  let H := fun s => headPath (sel s) s
  let O := fun s => openPath (sel s) s
  let W := fun s => wrapPath (sel s) s
  let X := fun s => openRest (sel s) s
  let Y := fun s => wrapRest (sel s) s
  have hn (s) : nodes (H s) = node s := (local_paths sel s).1
  have open_nodes (s) : nodes (O s) + bag nodes (X s) = node s := (local_paths sel s).2.1
  have wn (s) : nodes (W s) + bag nodes (Y s) = node s := (local_paths sel s).2.2.1
  have he (s) : edges (H s) + ab s + cd s = wanted sel s := (local_paths sel s).2.2.2.1
  have oe (s) : edges (O s) + bag edges (X s) + edges (W s) + bag edges (Y s) = wanted sel s :=
    (local_paths sel s).2.2.2.2.1
  have ends (s) : (H s).last=s.b ∧ (O s).first=s.a ∧ (O s).last=s.b ∧ (W s).last=s.b :=
    (local_paths sel s).2.2.2.2.2
  change (bag nodes (long (H _) O _ (O _) :: (_ ++ X _)) = _ ∧
    bag nodes (join (W _) (front _) :: back _ :: (_ ++ Y _)) = _) ∧ _
  dsimp only [lastTwo]
  simp only [bag,bag_append,bag_flat,Ring.blocks,long_nodes,long_edges,join_nodes,join_edges,
    add_zero,ringLinks,Vfront,Vback,Efront,Eback]
  constructor
  · constructor
    · change nodes (H _) + bag (fun i => nodes (O i)) r.middle + nodes (O _) +
        (bag (fun i => bag nodes (X i)) r.middle + bag nodes (X _)) = _
      rw [hn,←open_nodes r.last, show bag node r.middle = bag (fun i => nodes (O i)) r.middle +
        bag (fun i => bag nodes (X i)) r.middle by rw [←bag_add]; simp only [open_nodes]]
      ac_rfl
    · change nodes (W _) + frontNodes _ + (backNodes _ + (bag (fun i => nodes (W i) + bag nodes (Y i)) _ +
        bag nodes (Y _))) = _
      simp only [wn]; rw [←Vpair r.first,←wn r.last]; ac_rfl
  · change (edges (H _) + bag (fun i => edges (O i)) _ + edges (O _) +
      gaps (fun i => (O i).last) (fun i => (O i).first) (H _).last _ (O _).first +
      (bag (fun i => bag edges (X i)) _ + bag edges (X _))) +
      (edges (W _) + wire (W _).last r.first.a + ab _ + (cd _ +
        (bag (fun i => edges (W i) + bag edges (Y i)) _ + bag edges (Y _)))) = _
    simp only [(ends _).1,(ends _).2.1,(ends _).2.2.1,(ends _).2.2.2,bag_add]
    rw [←he r.first,←oe r.last,
      show bag (wanted sel) r.middle = bag (fun i => edges (O i)) r.middle +
        bag (fun i => bag edges (X i)) r.middle + bag (fun i => edges (W i)) r.middle +
        bag (fun i => bag edges (Y i)) r.middle by
          rw [←bag_add,←bag_add,←bag_add]; simp only [oe]]
    ac_rfl

/-- The two ring orders encode the outgoing d- and b-links independently. -/
def classes (sel : Square → Bool) (ds bs : List Ring) : List Forest :=
  [ds.flatMap (fun r => (firstThree r).1),
   ds.flatMap (fun r => (firstThree r).2.1),
   ds.flatMap (fun r => (firstThree r).2.2),
   bs.flatMap (fun r => (lastTwo sel r).1),
   bs.flatMap (fun r => (lastTwo sel r).2)]

private theorem left_network (ds : List Ring) :
    let a := ds.flatMap (fun r => (firstThree r).1)
    let b := ds.flatMap (fun r => (firstThree r).2.1)
    let c := ds.flatMap (fun r => (firstThree r).2.2)
    let all := ds.flatMap Ring.blocks
    (bag nodes a = bag node all ∧ bag nodes b = bag node all ∧ bag nodes c = bag node all) ∧
    bag edges a + bag edges b + bag edges c = bag colors1 all + bag (ringLinks Square.d) ds := by
  dsimp only
  simp only [bag_flat]
  have lift {α : Type} {f g : Ring → Bag α} (eq : ∀ r, f r = g r) : bag f ds = bag g ds :=
    congrArg (fun h => bag h ds) (funext eq)
  refine ⟨⟨lift (fun r => (family1 r).1.1), lift (fun r => (family1 r).1.2.1),
    lift (fun r => (family1 r).1.2.2)⟩,?_⟩
  rw [←bag_add,←bag_add,←bag_add]
  exact lift (fun r => (family1 r).2)

private theorem right_network (sel : Square → Bool) (bs : List Ring) :
    let a := bs.flatMap (fun r => (lastTwo sel r).1)
    let b := bs.flatMap (fun r => (lastTwo sel r).2)
    let all := bs.flatMap Ring.blocks
    (bag nodes a = bag node all ∧ bag nodes b = bag node all) ∧
    bag edges a + bag edges b = bag (wanted sel) all + bag (ringLinks Square.b) bs := by
  dsimp only
  simp only [bag_flat]
  have lift {α : Type} {f g : Ring → Bag α} (eq : ∀ r, f r = g r) : bag f bs = bag g bs :=
    congrArg (fun h => bag h bs) (funext eq)
  refine ⟨⟨lift (fun r => (family2 sel r).1.1), lift (fun r => (family2 sel r).1.2)⟩,?_⟩
  rw [←bag_add,←bag_add]
  exact lift (fun r => (family2 sel r).2)

private theorem local_edges (sel : Square → Bool) (s : Square) :
    colors1 s + wanted sel s = (↑(rim s) : Bag Edge) + ↑(rim s) + ↑(mates s) + ↑(mates s) + ↑(rounded sel s) := by
  change (lineBag s + lineBag s + bendBag s) + (ab s + ad s + cd s + ↑(rounded sel s)) =
    (ab s + bc s + cd s + ad s) + (ab s + bc s + cd s + ad s) +
    (ab s + cd s) + (ab s + cd s) + ↑(rounded sel s)
  unfold lineBag bendBag
  ac_rfl

/-- The first graph of the repaired exchange is closed along its transferred
wires. No hypothesis on the wires remaining in the second graph is needed. -/
def leftClasses (ds : List Ring) : List Forest :=
  [ds.flatMap (fun r => (firstThree r).1),
   ds.flatMap (fun r => (firstThree r).2.1),
   ds.flatMap (fun r => (firstThree r).2.2)]

def leftEdges (s : Square) : List Edge :=
  let forward := [edge s.a s.b,edge s.b s.c,edge s.c s.d]
  forward ++ forward ++ [edge s.a s.b,edge s.a s.d,edge s.c s.d]

theorem leftClasses_spec (ds : List Ring) :
    let rows := ds.flatMap Ring.blocks
    (∀ f∈leftClasses ds, (cities f).Perm (rows.flatMap towns)) ∧
      ((leftClasses ds).flatMap classEdges).Perm
        (rows.flatMap leftEdges ++ ds.flatMap (links Square.d)) := by
  obtain ⟨⟨a,b,c⟩,e⟩ := left_network ds
  constructor
  · intro l hl
    apply Multiset.coe_eq_coe.mp
    change (↑(l.flatMap Path.vertices) : Bag Nat) = ↑((ds.flatMap Ring.blocks).flatMap towns)
    rw [flat_bag,flat_bag]
    simp only [leftClasses,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl|rfl
    exact a
    exact b
    exact c
  · apply Multiset.coe_eq_coe.mp
    simp only [leftClasses,List.flatMap_cons,List.flatMap_nil,List.append_nil,←Multiset.coe_add]
    simp only [classEdges,flat_bag,links_eq]
    have localEq (s : Square) : (↑(leftEdges s) : Bag Edge) = colors1 s := by
      change (ab s + bc s + cd s + (ab s + bc s + cd s + (ab s + ad s + cd s))) =
        lineBag s + lineBag s + bendBag s
      unfold lineBag bendBag
      ac_rfl
    simpa only [localEq,add_assoc] using e

/-- All five classes visit every listed city with its original multiplicity.
Their edge copies are exactly two rims, two matchings, the selected pair of half-edges per square, and both
exterior systems. Thus pairwise distinct city labels give five spanning
path forests. The number of squares and the parities of the rings are free. -/
theorem network (sel : Square → Bool) (ds bs : List Ring) (same : (ds.flatMap Ring.blocks).Perm (bs.flatMap Ring.blocks)) :
    let sq := ds.flatMap Ring.blocks
    let cover := sq.flatMap rim
    let matching := sq.flatMap mates
    let moved := ds.flatMap (links Square.d)
    let kept := bs.flatMap (links Square.b)
    (∀ f ∈ classes sel ds bs, (cities f).Perm (sq.flatMap towns)) ∧
    ((classes sel ds bs).flatMap classEdges).Perm
      (cover ++ cover ++ matching ++ matching ++ sq.flatMap (rounded sel) ++ moved ++ kept) := by
  obtain ⟨⟨a,b,c⟩,e⟩ := left_network ds
  obtain ⟨⟨d,f⟩,g⟩ := right_network sel bs
  let sq := ds.flatMap Ring.blocks
  rw [←bag_perm node same] at d f
  rw [←bag_perm (wanted sel) same] at g
  constructor
  · intro l hl
    apply Multiset.coe_eq_coe.mp
    change (↑(l.flatMap Path.vertices) : Bag Nat) = ↑(sq.flatMap towns)
    rw [flat_bag,flat_bag]
    simp only [classes,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl|rfl|rfl|rfl
    exact a
    exact b
    exact c
    exact d
    exact f
  · apply Multiset.coe_eq_coe.mp
    simp only [classes,List.flatMap_cons,List.flatMap_nil,List.append_nil,←Multiset.coe_add]
    change (↑(_ : List Edge) : Bag Edge) + _ = _
    simp only [classEdges,flat_bag,←Multiset.coe_add]
    change bag edges _ + (bag edges _ + (bag edges _ + (bag edges _ + bag edges _))) =
      bag (fun s => ↑(rim s)) sq + bag (fun s => ↑(rim s)) sq + bag (fun s => ↑(mates s)) sq +
      bag (fun s => ↑(mates s)) sq + bag (fun s => ↑(rounded sel s)) sq + bag (fun r => ↑(links Square.d r)) ds +
      bag (fun r => ↑(links Square.b r)) bs
    simp only [links_eq]
    rw [show ∀ x y z u v : Bag Edge, x+(y+(z+(u+v))) = (x+y+z)+(u+v) by intros; ac_rfl,e,g]
    have local_sum : bag colors1 sq + bag (wanted sel) sq =
        bag (fun s => ↑(rim s)) sq + bag (fun s => ↑(rim s)) sq +
        bag (fun s => ↑(mates s)) sq + bag (fun s => ↑(mates s)) sq + bag (fun s => ↑(rounded sel s)) sq := by
      rw [←bag_add]
      simp only [local_edges,bag_add]
    change (bag colors1 sq + _) + (bag (wanted sel) sq + _) = _
    rw [show ∀ x y z u : Bag Edge, (x+y)+(z+u) = (x+z)+y+u by intros; ac_rfl,local_sum]

/-- Per-square comparison is enough; the admissible roundings are independent. -/
def takeDiagonal (w : TourAlgorithm.Weights) (s : Square) :=
  decide (edgeWeight w (mates s) < edgeWeight w (diagonals s))

private theorem rounded_weight (w : TourAlgorithm.Weights) (sq : List Square) :
    edgeWeight w (sq.flatMap mates) + edgeWeight w (sq.flatMap diagonals) ≤
      2 * edgeWeight w (sq.flatMap (rounded (takeDiagonal w))) := by
  have one (s : Square) : edgeWeight w (mates s) + edgeWeight w (diagonals s) ≤
      2 * edgeWeight w (rounded (takeDiagonal w) s) := by
    unfold rounded takeDiagonal
    by_cases h : edgeWeight w (mates s) < edgeWeight w (diagonals s) <;> simp [h] <;> omega
  induction sq with
  | nil => simp [edgeWeight,total]
  | cons s sq ih =>
    simp only [List.flatMap_cons,edgeWeight,total_append] at *
    have := one s
    omega

/-- Complete the five constructed forests and return the best tour. Here H
may be the optimal tour value whenever the source cover, matching, and
relaxed-cover estimates hold for this closed network. -/
theorem four_fifths (w : TourAlgorithm.Weights) (sym : ∀ i j, w i j = w j i)
    (nn : ∀ i j, 0 ≤ w i j) (ds bs : List Ring)
    (same : (ds.flatMap Ring.blocks).Perm (bs.flatMap Ring.blocks)) (H : Int)
    (hC : H ≤ edgeWeight w ((ds.flatMap Ring.blocks).flatMap rim))
    (hM : H ≤ 2 * edgeWeight w ((ds.flatMap Ring.blocks).flatMap mates))
    (hR : 2*H ≤ 2 * edgeWeight w (ds.flatMap (links Square.d) ++ bs.flatMap (links Square.b)) +
        edgeWeight w ((ds.flatMap Ring.blocks).flatMap mates) +
        edgeWeight w ((ds.flatMap Ring.blocks).flatMap diagonals)) :
    let vs := (ds.flatMap Ring.blocks).flatMap towns
    let tour := finish w vs (classes (takeDiagonal w) ds bs)
    tour.Perm vs ∧ 4*H ≤ 5*cycleCost w tour := by
  let sq := ds.flatMap Ring.blocks
  let z := sq.flatMap (rounded (takeDiagonal w))
  let whole := ds.flatMap (links Square.d) ++ bs.flatMap (links Square.b)
  obtain ⟨spans,partition⟩ := network (takeDiagonal w) ds bs same
  have part : ((classes (takeDiagonal w) ds bs).flatMap classEdges).Perm
      (sq.flatMap rim ++ sq.flatMap rim ++ sq.flatMap mates ++ sq.flatMap mates ++ (whole ++ heavier w z z)) := by
    apply partition.trans
    simp only [heavier,le_refl,if_true,List.append_assoc,whole,z,sq]
    apply List.Perm.append_left
    apply List.Perm.append_left
    apply List.Perm.append_left
    apply List.Perm.append_left
    exact List.perm_append_comm.trans (by simp [List.append_assoc])
  apply five_classes w _ sym nn H _ _ whole z z (classes (takeDiagonal w) ds bs) rfl spans part hC hM
  have paid := rounded_weight w sq
  change 2*H ≤ 2*edgeWeight w whole + edgeWeight w (sq.flatMap mates) + edgeWeight w (sq.flatMap diagonals) at hR
  change edgeWeight w (sq.flatMap mates) + edgeWeight w (sq.flatMap diagonals) ≤ 2*edgeWeight w z at paid
  omega

end OrdinarySquareRing
#print axioms OrdinarySquareRing.network
#print axioms OrdinarySquareRing.four_fifths
