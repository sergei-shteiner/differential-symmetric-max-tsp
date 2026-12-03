import Mathlib.Data.List.OfFn
import Mathlib.Data.Fintype.Basic
import OrdinaryColors
import OrdinaryCoverGadgets

/-! A square with six selected internal half-edge incidences has exactly two
external incidences. They may enter at the same city. This certificate keeps
the two exterior ports available on distinct paths and rounds the actual
internal half-edges in complementary pairs. Edge and half-edge indices agree
with the split gadget in OrdinaryCoverGadgets. -/

namespace OrdinarySixPortSquares
open OrdinaryColors OrdinaryCoverGadgets PathSplice

abbrev Corner := Fin 4
abbrev Mating := Fin 3
abbrev Triple := Fin 20
abbrev Color := Fin 5

def towns : List Nat := [0,1,2,3]
def side (e : Nat) : Edge :=
  let v := (OrdinaryCoverGadgets.edges .square)[e]?.getD (0,0)
  edge v.1 v.2

def mates (m : Mating) : List Nat := if m = 0 then [0,2] else if m = 1 then [1,3] else [4,5]
private def triples : Array (List Nat) := #[
  [0,1,2], [0,1,3], [0,1,4], [0,1,5], [0,2,3], [0,2,4], [0,2,5], [0,3,4], [0,3,5], [0,4,5], [1,2,3], [1,2,4], [1,2,5], [1,3,4], [1,3,5], [1,4,5], [2,3,4], [2,3,5], [2,4,5], [3,4,5]]

def rounded (r : Triple) : List Nat := triples[r.val]?.getD []
def internally (m : Mating) (r : Triple) : List Edge :=
  let rim := [0,1,2,3]
  (rim ++ rim ++ mates m ++ mates m ++ rounded r).map side

private def book : Array (Path Nat) := #[
  .chain 0 [1,2] 3,
  .chain 0 [1,3] 2,
  .chain 0 [2,1] 3,
  .chain 0 [2,3] 1,
  .chain 0 [3,1] 2,
  .chain 0 [3,2] 1,
  .chain 1 [0,2] 3,
  .chain 1 [0,3] 2,
  .chain 1 [2,0] 3,
  .chain 1 [3,0] 2,
  .chain 2 [0,1] 3,
  .chain 2 [1,0] 3]

-- Each hexadecimal digit names a Hamiltonian path. The kernel checks the
-- entire decoded path family against the original edge multiset below.
private def plans : Array Nat := #[
  0x77000,0xb7700,0xb7600,0xb7100,0x77700,0x77600,0x77100,0xb7760,0xb7710,0xa7700,0x77500,0x76500,0x75100,0x87700,0x77400,0x97000,0x77650,0x77510,0x77300,0x97700,
  0xbb550,0xbbb55,0xbb850,0xbb540,0xbb755,0xb8750,0xb7540,0xbb875,0xbb754,0xb8740,0xbb555,0xb8550,0xb5540,0xbb855,0xbb554,0xb8540,0xb8755,0xb7554,0x87540,0xb8754,
  0x99000,0xb9900,0xa9800,0xa9400,0x99700,0x99600,0x99100,0xb9960,0xb9910,0xa9900,0x99500,0x98300,0x94300,0x99800,0x99400,0x99200,0x98730,0x99510,0x99300,0x99900]

def path (m : Mating) (r : Triple) (j : Color) : Path Nat :=
  let c := plans[20*m.val+r.val]?.getD 0
  book[((c >>> (4*j.val)) &&& 15)]?.getD (.single 0)

def endsAt (p : Path Nat) (q : Corner) : Bool := p.first == q.val || p.last == q.val
def incident (q : Corner) (e : Nat) : Bool :=
  let u := side e
  u.1 == q.val || u.2 == q.val

set_option maxHeartbeats 4000000 in
theorem paths_exact : ∀ (m : Mating) (r : Triple),
    (∀ j : Color, (path m r j).vertices.Perm towns) ∧
    (classEdges (List.ofFn (path m r))).Perm (internally m r) := by decide

/- Two distinct boundary corners can always be assigned different paths.
For coincident corners this only requires that at most two of the three
rounded edges touch the shared corner. -/
set_option maxHeartbeats 6000000 in
theorem available : ∀ (m : Mating) (r : Triple) (a b : Corner),
    (a ≠ b ∨ (rounded r).all (incident a) = false) →
    ∃ i j : Color, i ≠ j ∧ endsAt (path m r i) a = true ∧ endsAt (path m r j) b = true := by decide

/-- A mask in the original split-edge indexing, high six bits followed by
low six bits. This representation keeps the kernel's finite checks shallow. -/
structure Selection where
  hi : Fin 64
  lo : Fin 64

def Selection.selected (s : Selection) (p : Nat) : Bool :=
  (if p < 6 then s.lo.val else s.hi.val).testBit (p % 6)

def Selection.load (s : Selection) (q : Corner) :=
  count s.selected ((groups .square)[q.val]?.getD [])
def Selection.admissible (s : Selection) : Bool :=
  count s.selected (slots .square) == 6 &&
    [0,1,2,3].all (fun (q : Corner) => decide (s.load q ≤ 2))

-- Each ten-bit entry gives two indices into the twenty triples. Entries for
-- inadmissible inputs are unused. The identity checked below compares every
-- edge's original two incidence bits with its exact rounded multiplicity.
private def splits : Array Nat := #[
  0x0,
  0x14050000200000000020000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x14050000200000000020000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x14a001445100000144510002100000000001415040020400000002040000000000000000000141504002040000000204000000000000000000840000000000000000000000000000000000000,
  0x16058000280000000028000000000000000000100000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x16a002008000000200800002900000000001a068000380000000038000000000000000000001a0680003800000000380000000000000000001040000000000000000000000000000000000000,
  0x16a002000000000200000000000000000001a000000000000000000000000000000000000001a0000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x20a000000020a002040000000000001aa00201000000020100000000000000000000001aa002010000000201000000000000000001a100000000000000000000000000000000000,
  0x28000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x200800002900000000001a06800038000000003800000000000000000000000000000000000000380000000000000000001040000000000000000000000000000000000000,
  0x200800002900000000001a06800038000000003800000000000000000000000000000000000000380000000000000000001040000000000000000000000000000000000000,
  0x20a002048100000000001aa0020180400002018040039000000000000000000000000000000201804003900000000001a168400384000000038400000000000000000,
  0x165594002940000000001625880028800000002880000000000000000000000000000000000000288000000000000000001080000000000000000000000000000000000000,
  0x20b002058140000000001ab0020280800002028080039400000000000000000000000000000202808003940000000001a268800388000000038800000000000000000,
  0x20b002050000000000001ab0020200000002020000000000000000000000000000000000000202000000000000000001a200000000000000000000000000000000000,
  0x2100000000000000000020d000000020d002070000000000000000000000000000000020d002070000000000001ad001a700000001a7000000000000000,
  0x60000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x18a002208800000000880003100000000000007000040000000000000000000000000000000000700004000000000000000000000000000000000000000000000000000000000000000000000,
  0x18a002208800000000880003100000000000007000040000000000000000000000000000000000700004000000000000000000000000000000000000000000000000000000000000000000000,
  0x22a000000022a002248900000000001ca00221884000000088400410000000000000001ca0022188400000008840041000000000000070400404000000000000000000000000000,
  0x18b002409000000000900003140000000000007800048000000000000000000000000000000000780004800000000000000000000000000000000000000000000000000000000000000000000,
  0x24a000000024a002449100000000001ea00260980000000098000490000000000000001ea0026098000000009800049000000000000078400484000000000000000000000000000,
  0x24a000000024a002440000000000001ea00260000000000000000000000000000000001ea0026000000000000000000000000000000000000000000000000000000000000000000,
  0x2300000000000000000026a000000026a00264000000000000000000000026a000000026a002640000000000001cd002610000000000000000000000000,
  0x900003140000000000007800048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x24a002449100000000001ea00260980000000098000490000000000000000000000000000000009800049000000000000078400484000000000000000000000000000,
  0x24a002449100000000001ea00260980000000098000490000000000000000000000000000000009800049000000000000078400484000000000000000000000000000,
  0x2300000000000000000026a000000026a002649900000000000000000000000000000026a002649900000000001cd0026198400000009840041c0000000,
  0x24b002459140000000001eb00242908000000090800494000000000000000000000000000000009080049400000000000078800488000000000000000000000000000,
  0x2500000000000000000026b000000026b002659940000000000000000000000000000026b002659940000000001ed0026298800000009880049c0000000,
  0x2500000000000000000026b000000026b002650000000000000000000000000000000026b002650000000000001ed002620000000000000000000000000,
  0x27000000000000000000000000000000000000002700000000000000000026d000000026d0026700000,
  0x18060000300000000030000000000000000000180000000000000000000000000000000000000018000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1c0700004000000000400000000000000000001840000000000000000000000000000000000000,
  0x18a002208800000220880003100000000001c070000400000000040000000000000000000001c0700004000000000400000000000000000001840000000000000000000000000000000000000,
  0x1ca002218840000221884004100000000001c170400404000000040400000000000000000,
  0x18b002409000000240900003140000000001e078000480000000048000000000000000000001e0780004800000000480000000000000000001880000000000000000000000000000000000000,
  0x1ea002609800000260980004900000000001e178400484000000048400000000000000000,
  0x24a000000024a002440000000000001ea00260000000026000000000000000000000001ea002600000000260000000000000000001e100000000000000000000000000000000000,
  0x26a000000026a002640000000000001cd002610000000261000000000000000,
  0x240900003140000000001e07800048000000004800000000000000000000000000000000000000480000000000000000001880000000000000000000000000000000000000,
  0x260980004900000000001e178400484000000048400000000000000000,
  0x24a002449100000000001ea0026098000002609800049000000000000000000000000000000260980004900000000001e178400484000000048400000000000000000,
  0x26a002649900000000001cd0026198400002619840041c0000000,
  0x24b002459140000000001eb0024290800002429080049400000000000000000000000000000242908004940000000001e278800488000000048800000000000000000,
  0x26b002659940000000001ed0026298800002629880049c0000000,
  0x2500000000000000000026b000000026b002650000000000000000000000000000000026b002650000000000001ed002620000000262000000000000000,
  0x2700000000000000000026d000000026d0026700000,
  0x18c0018661800000006180031800000000000060c0030c0000000000000000000000000000000060c0030c0000000000000000000000000000000000000000000000000000000000000000000,
  0x1cc0022388c000000088c0041800000000000070c0040c000000000000000000000000000,
  0x22c000000022c002268980000000001cc0022388c000000088c00418000000000000001cc0022388c000000088c0041800000000000070c0040c000000000000000000000000000,
  0x22e000000022e002288a00000000001ce001c87200000000720004200000000,
  0x24c000000024c002469180000000001ec0024390c000000090c00498000000000000001ec0024390c000000090c0049800000000000078c0048c000000000000000000000000000,
  0x26c000000026c002669980000000001ee0026398c000000098c004a00000000,
  0x2510000000000000000026c000000026c00266000000000000000000000026c000000026c002660000000000001ee002630000000000000000000000000,
  0x2710000000000000000026e000000026e0026800000,
  0x24c002469180000000001ec0024390c000000090c004980000000000000000000000000000000090c0049800000000000078c0048c000000000000000000000000000,
  0x26c002669980000000001ee0026398c000000098c004a00000000,
  0x2510000000000000000026c000000026c002669980000000000000000000000000000026c002669980000000001ee0026398c000000098c004a00000000,
  0x2710000000000000000026e000000026e002689a000,
  0x2520000000000000000024f000000024f002499240000000000000000000000000000024f002499240000000001ef001e97a400000007a4004a40000000,
  0x2720000000000000000026f000000026f002699a400,
  0x27200000000000000000000000000000000000002720000000000000000026f000000026f0026900000,
  0x273]

def Selection.half (s : Selection) (back : Bool) : Triple :=
  let packed := splits[s.hi.val]?.getD 0
  let code := (packed >>> (10*s.lo.val + if back then 5 else 0)) &&& 31
  ⟨code % 20, Nat.mod_lt _ (by decide)⟩

def Selection.exact (s : Selection) : Bool :=
  (ix .square).all (fun e =>
    bit ((rounded (s.half false)).contains e) + bit ((rounded (s.half true)).contains e) ==
    bit (s.selected (2*e)) + bit (s.selected (2*e+1))) &&
  [0,1,2,3].all (fun (q : Corner) => s.load q != 0 ||
    (!(rounded (s.half false)).all (incident q) && !(rounded (s.half true)).all (incident q)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem split_exact : ∀ h l, (Selection.mk h l).admissible = true →
    (Selection.mk h l).exact = true := by decide

theorem boundary_available (s : Selection) (ok : s.admissible = true) (m : Mating)
    (a b : Corner) (ports : a = b → s.load a = 0) (back : Bool) :
    ∃ i j : Color, i ≠ j ∧ endsAt (path m (s.half back) i) a = true ∧
      endsAt (path m (s.half back) j) b = true := by
  apply available
  by_cases eq : a = b
  · right
    have sound := (Bool.and_eq_true_iff.mp (split_exact s.hi s.lo ok)).2
    have mem : a ∈ ([0,1,2,3] : List Corner) := (by decide : ∀ a : Corner, a ∈ ([0,1,2,3] : List Corner)) a
    have load := List.all_eq_true.mp sound a mem
    simp [ports eq] at load
    cases back <;> simp_all
  · exact Or.inl eq

end OrdinarySixPortSquares

namespace OrdinarySixPortSquares
open OrdinaryCoverGadgets

private def pack6 (a b c d e f : Bool) : Fin 64 :=
  ⟨(bit a + 2*bit b + 4*bit c + 8*bit d + 16*bit e + 32*bit f) % 64, Nat.mod_lt _ (by decide)⟩
private theorem unpack6 : ∀ a b c d e f (j : Fin 6),
    (pack6 a b c d e f).val.testBit j.val = [a,b,c,d,e,f][j.val]?.getD false := by decide

/-- Read the twelve actual b-matching port bits in their original order. -/
def fromGadget (g : State) : Selection :=
  let v := g.out
  ⟨pack6 (v 6) (v 7) (v 8) (v 9) (v 10) (v 11), pack6 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)⟩

theorem fromGadget_slots (g : State) (p : Fin 12) : (fromGadget g).selected p.val = g.out p.val := by
  let l := unpack6 (g.out 0) (g.out 1) (g.out 2) (g.out 3) (g.out 4) (g.out 5)
  let h := unpack6 (g.out 6) (g.out 7) (g.out 8) (g.out 9) (g.out 10) (g.out 11)
  obtain ⟨j,hj⟩ := p
  have values : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 := by omega
  rcases values with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change (pack6 (g.out 0) (g.out 1) (g.out 2) (g.out 3) (g.out 4) (g.out 5)).val.testBit 0 = g.out 0
    exact l 0
  · change (pack6 (g.out 0) (g.out 1) (g.out 2) (g.out 3) (g.out 4) (g.out 5)).val.testBit 1 = g.out 1
    exact l 1
  · change (pack6 (g.out 0) (g.out 1) (g.out 2) (g.out 3) (g.out 4) (g.out 5)).val.testBit 2 = g.out 2
    exact l 2
  · change (pack6 (g.out 0) (g.out 1) (g.out 2) (g.out 3) (g.out 4) (g.out 5)).val.testBit 3 = g.out 3
    exact l 3
  · change (pack6 (g.out 0) (g.out 1) (g.out 2) (g.out 3) (g.out 4) (g.out 5)).val.testBit 4 = g.out 4
    exact l 4
  · change (pack6 (g.out 0) (g.out 1) (g.out 2) (g.out 3) (g.out 4) (g.out 5)).val.testBit 5 = g.out 5
    exact l 5
  · change (fromGadget g).selected 6 = g.out 6
    unfold Selection.selected
    rw [if_neg (by decide : ¬ (6 : Nat) < 6), show (6 : Nat) % 6 = 0 by decide]
    exact h 0
  · change (fromGadget g).selected 7 = g.out 7
    unfold Selection.selected
    rw [if_neg (by decide : ¬ (7 : Nat) < 6), show (7 : Nat) % 6 = 1 by decide]
    exact h 1
  · change (fromGadget g).selected 8 = g.out 8
    unfold Selection.selected
    rw [if_neg (by decide : ¬ (8 : Nat) < 6), show (8 : Nat) % 6 = 2 by decide]
    exact h 2
  · change (fromGadget g).selected 9 = g.out 9
    unfold Selection.selected
    rw [if_neg (by decide : ¬ (9 : Nat) < 6), show (9 : Nat) % 6 = 3 by decide]
    exact h 3
  · change (fromGadget g).selected 10 = g.out 10
    unfold Selection.selected
    rw [if_neg (by decide : ¬ (10 : Nat) < 6), show (10 : Nat) % 6 = 4 by decide]
    exact h 4
  · change (fromGadget g).selected 11 = g.out 11
    unfold Selection.selected
    rw [if_neg (by decide : ¬ (11 : Nat) < 6), show (11 : Nat) % 6 = 5 by decide]
    exact h 5


private theorem count_ext (f g : Nat → Bool) (l : List Nat) (eq : ∀ p ∈ l, f p = g p) :
    count f l = count g l := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  rw [eq p hp]

theorem fromGadget_load (g : State) (q : Corner) :
    (fromGadget g).load q = count g.out ((groups .square)[q.val]?.getD []) := by
  apply count_ext
  intro p hp
  have bound : ∀ i : Corner, (((groups .square)[i.val]?.getD []).all (fun (t : Nat) => decide (t<12))) = true := by decide
  exact fromGadget_slots g ⟨p,of_decide_eq_true (List.all_eq_true.mp (bound q) p hp)⟩

private theorem bit_le_one (b : Bool) : bit b ≤ 1 := by cases b <;> decide

/-- In a valid six-incidence square the two exterior ports occur at distinct
cities. The larger local routing certificate also accepts coincident ports. -/
theorem actual_degrees (g : State) (ok : check .square g = true) (six : count g.out (slots .square) = 6)
    (q : Corner) : 1 ≤ (fromGadget g).load q ∧ (fromGadget g).load q ≤ 2 := by
  have sum := half_count .square g ok
  change count g.out (slots .square) + 2 * count g.mate (ix .square) = 6 at sum
  rw [six] at sum
  have none : count g.mate (ix .square) = 0 := by omega
  have noMate (e : Fin 6) : bit (g.mate e.val) = 0 := by
    change ( [bit (g.mate 0), bit (g.mate 1), bit (g.mate 2), bit (g.mate 3), bit (g.mate 4), bit (g.mate 5)] : List Nat).sum = 0 at none
    simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at none
    obtain ⟨e,he⟩ := e
    have values : e=0 ∨ e=1 ∨ e=2 ∨ e=3 ∨ e=4 ∨ e=5 := by omega
    rcases values with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only <;> omega
  have port (p : Fin 12) : bit (g.out p.val) + bit (g.aux p.val) = 1 := by
    have chk := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
    have mem : p.val ∈ slots .square := List.mem_range.mpr p.isLt
    have eq := beq_iff_eq.mp (List.all_eq_true.mp chk p.val mem)
    have z := noMate ⟨p.val/2, by have := p.isLt; omega⟩
    change bit (g.mate (p.val/2)) = 0 at z
    simpa [z] using eq
  have corner := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2).1
  have hub := beq_iff_eq.mp (List.all_eq_true.mp corner q.val (List.mem_range.mpr q.isLt))
  have small := bit_le_one (g.hub q.val)
  rw [fromGadget_load]
  have p0 := port 0; have p1 := port 1; have p2 := port 2; have p3 := port 3
  have p4 := port 4; have p5 := port 5; have p6 := port 6; have p7 := port 7
  have p8 := port 8; have p9 := port 9; have pa := port 10; have pb := port 11
  change bit (g.out 0) + bit (g.aux 0) = 1 at p0
  change bit (g.out 1) + bit (g.aux 1) = 1 at p1
  change bit (g.out 2) + bit (g.aux 2) = 1 at p2
  change bit (g.out 3) + bit (g.aux 3) = 1 at p3
  change bit (g.out 4) + bit (g.aux 4) = 1 at p4
  change bit (g.out 5) + bit (g.aux 5) = 1 at p5
  change bit (g.out 6) + bit (g.aux 6) = 1 at p6
  change bit (g.out 7) + bit (g.aux 7) = 1 at p7
  change bit (g.out 8) + bit (g.aux 8) = 1 at p8
  change bit (g.out 9) + bit (g.aux 9) = 1 at p9
  change bit (g.out 10) + bit (g.aux 10) = 1 at pa
  change bit (g.out 11) + bit (g.aux 11) = 1 at pb
  obtain ⟨q,hq⟩ := q
  have values : q=0 ∨ q=1 ∨ q=2 ∨ q=3 := by omega
  rcases values with rfl|rfl|rfl|rfl <;> simp [groups,count] at * <;> omega

theorem fromGadget_admissible (g : State) (ok : check .square g = true) (six : count g.out (slots .square) = 6) :
    (fromGadget g).admissible = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply beq_iff_eq.mpr
    rw [←six]
    apply count_ext
    intro p hp
    exact fromGadget_slots g ⟨p,List.mem_range.mp hp⟩
  · apply List.all_eq_true.mpr
    intro q _
    exact decide_eq_true (actual_degrees g ok six q).2

end OrdinarySixPortSquares

#print axioms OrdinarySixPortSquares.actual_degrees
#print axioms OrdinarySixPortSquares.fromGadget_admissible
