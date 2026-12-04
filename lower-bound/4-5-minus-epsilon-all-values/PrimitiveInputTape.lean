import PrimitiveInputLoad
import PrimitiveHeap

/-! Initial heap from a sequential external tape over the four-symbol
alphabet of PrimitiveInputLoad. Reads, stack moves and cell allocations
are the transitions themselves. The length bound covers every heap cell
in the initial state of the primitive tree interpreter. -/
namespace PrimitiveInput
open PrimitiveTree (Tree)
open PrimitiveHeap (Cell Heap Ref)
open OperationalTrace (Within)
open OrdinaryRationalExactWork (Input Represents payload)

private def symbols : Heap := [(1,1),(1,0),(0,0)]
private def address : Token → Nat
  | .empty => 0
  | .join => 1
  | .bit false => 2
  | .bit true => 3

private theorem next_pair {h : Heap} {a b : Nat} {x y : Tree} (p : Ref h a x) (q : Ref h b y) :
    Ref ((a,b)::h) (h.length+1) (.pair x y) := by
  apply Ref.pair (by omega) (by simp) _ (p.extend _) (q.extend _)
  simp

private theorem base_symbol (t : Token) : Ref symbols (address t) (token t) := by
  have one : Ref [(0,0)] 1 (.pair .nil .nil) := next_pair (h:=[]) Ref.nil Ref.nil
  have two : Ref [(1,0),(0,0)] 2 (.pair (.pair .nil .nil) .nil) :=
    next_pair one Ref.nil
  have three : Ref symbols 3 (.pair (.pair .nil .nil) (.pair .nil .nil)) :=
    next_pair (one.extend (1,0)) (one.extend (1,0))
  cases t with
  | empty => exact .nil
  | join => exact (one.extend _).extend _
  | bit b =>
    cases b
    · exact two.extend _
    · exact three

inductive TapeState where
  | scan (input pending : List Token)
  | build (pending : List Token) (heap : Heap) (size root : Nat)
  | wrap (heap : Heap) (size fields : Nat)
  | done (heap : Heap) (root : Nat)

/-- No traversal hides in a transition. The size register is an explicit
successor counter and the token table has exactly four possible outputs. -/
def tapeStep : TapeState → TapeState
  | .scan (t::rest) pending => .scan rest (t::pending)
  | .scan [] pending => .build pending symbols 3 0
  | .build (t::rest) h n p => .build rest ((address t,p)::h) (n+1) (n+1)
  | .build [] h n p => .wrap ((p,0)::h) (n+1) (n+1)
  | .wrap h n p => .done ((0,p)::h) (n+1)
  | .done h p => .done h p

private theorem scan_run (xs acc : List Token) :
    Within tapeStep (.scan xs acc) (.build (xs.reverse++acc) symbols 3 0) (xs.length+1) := by
  induction xs generalizing acc with
  | nil => exact Within.one rfl
  | cons x xs ih =>
    have one : tapeStep (.scan (x::xs) acc) = .scan xs (x::acc) := rfl
    simpa [List.reverse_cons,List.append_assoc,Nat.add_comm,Nat.add_left_comm] using
      (Within.one one).seq (ih (x::acc))

private theorem build_run (xs : List Token) (h : Heap) (data : List Token) (p : Nat)
    (root : Ref h p (chain token data)) (table : ∀ t, Ref h (address t) (token t)) :
    ∃ j out, Within tapeStep (.build xs h h.length p) (.done j out) (xs.length+2) ∧
      Ref j out (reading (chain token (xs.reverse++data)) .nil) ∧ j.length=h.length+xs.length+2 := by
  induction xs generalizing h data p with
  | nil =>
    refine ⟨(0,h.length+1)::(p,0)::h,h.length+2,?_,?_,by simp⟩
    · exact (Within.single _).seq (Within.single _)
    · simpa only [List.reverse_nil,List.nil_append,reading] using
        (next_pair Ref.nil (next_pair root Ref.nil))
  | cons t xs ih =>
    let j := (address t,p)::h
    have r : Ref j (h.length+1) (chain token (t::data)) := next_pair (table t) root
    obtain ⟨k,a,run,ok,len⟩ := ih j (t::data) (h.length+1) r (fun x => (table x).extend _)
    have first : tapeStep (.build (t::xs) h h.length p) = .build xs j j.length (h.length+1) := rfl
    refine ⟨k,a,?_,?_,?_⟩
    · simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using (Within.one first).seq run
    · simpa [List.reverse_cons,List.append_assoc] using ok
    · simpa [j,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using len

theorem tape_load (wire : List Token) :
    ∃ h p, Within tapeStep (.scan wire []) (.done h p) (2*wire.length+3) ∧
      Ref h p (reading (chain token wire) .nil) ∧ h.length = wire.length+5 := by
  have scan := scan_run wire []
  obtain ⟨h,p,build,ref,len⟩ := build_run wire.reverse symbols [] 0 Ref.nil base_symbol
  simp only [List.append_nil] at scan
  refine ⟨h,p,?_,by simpa using ref,?_⟩
  · simpa [symbols,Nat.mul_comm,two_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using scan.seq build
  · simpa [symbols,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using len

/-- Both initialization time and starting heap size depend only
polynomially on the original (binary, keyed) rational instance. -/
theorem packet_heap {n} (data : Input n) (w : RationalInput.Instance n) (v : Represents data w) :
    let wire := (packet data).wire []
    ∃ h p, Within tapeStep (.scan wire []) (.done h p) (60*(payload data+1)^2+3) ∧
      Ref h p (reading (chain token wire) .nil) ∧ h.length ≤ 30*(payload data+1)^2+5 := by
  dsimp only
  have len := wire_length (packet data) []
  have cost := packet_work data w v
  obtain ⟨h,p,r,ok,sz⟩ := tape_load ((packet data).wire [])
  simp only [List.length_nil,Nat.add_zero] at len
  exact ⟨h,p,r.mono (by omega),ok,by omega⟩
end PrimitiveInput
#print axioms PrimitiveInput.packet_heap
