import PrimitiveHeap
import PrimitiveSourceCodec

/-! Read back the output from its heap address onto a binary tape. The
decoder follows both pointers of each output pair and emits one tag for
each visited constructor. Sharing can expand a general tree; for a tour
the expanded unary-city encoding has quadratic size in the city count. -/
namespace PrimitiveOutput
open PrimitiveTree (Tree)
open PrimitiveHeap (Heap Cell Ref)
open OperationalTrace (Within)

def tags : Tree → List Bool
  | .nil => [false]
  | .pair a b => true :: (tags a ++ tags b)

inductive State where
  | visit (todo : List Nat) (rev : List Bool)
  | seek (remaining address : Nat) (todo : List Nat) (rev : List Bool)
  | scan (index : Nat) (cells : Heap) (todo : List Nat) (rev : List Bool)
  | reverse (rev out : List Bool)
  | halt (out : List Bool)

def step (h : Heap) (size : Nat) : State → State
  | .visit [] r => .reverse r []
  | .visit (0::k) r => .visit k (false::r)
  | .visit ((p+1)::k) r => .seek size (p+1) k r
  | .seek m 0 k r => .scan m h k r
  | .seek m (p+1) k r => .seek m.pred p k r
  | .scan _ [] k r => .visit k (false::r)
  | .scan 0 ((a,b)::_) k r => .visit (a::b::k) (true::r)
  | .scan (i+1) (_::hs) k r => .scan i hs k r
  | .reverse [] out => .halt out
  | .reverse (b::bs) out => .reverse bs (b::out)
  | .halt out => .halt out

private theorem seeking (h : Heap) (m p k r) : Within (step h h.length)
    (.seek m p k r) (.scan (m-p) h k r) (p+1) := by
  induction p generalizing m with
  | zero => exact Within.one rfl
  | succ p ih =>
    have t := Within.enter (step:=step h h.length) (a:=.seek m (p+1) k r) (by exact ih m.pred)
    have e : m.pred-p=m-(p+1) := by rw [Nat.pred_eq_sub_one,Nat.sub_sub]; omega
    rw [e] at t; exact t

private theorem scanning (h : Heap) {hs : Heap} {i a b : Nat} (atCell : hs[i]?=some (a,b)) (k r) :
    Within (step h h.length) (.scan i hs k r) (.visit (a::b::k) (true::r)) (i+1) := by
  induction i generalizing hs with
  | zero =>
    cases hs with
    | nil => simp at atCell
    | cons hd tl => simp at atCell; subst hd; exact Within.one rfl
  | succ i ih =>
    cases hs with
    | nil => simp at atCell
    | cons hd tl => exact Within.enter (by exact ih (by simpa only [List.getElem?_cons_succ] using atCell))

private theorem visit {h p x} (ok : Ref h p x) (k r) :
    Within (step h h.length) (.visit (p::k) r) (.visit k ((tags x).reverse++r))
      ((tags x).length*(h.length+4)) := by
  induction ok generalizing k r with
  | nil => exact (Within.one (by rfl)).mono (by simp [tags])
  | @pair p a b x y hp hl cell _ _ left right =>
    obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
    have read := (seeking h h.length (p+1) k r).seq (scanning h cell k r)
    have first := Within.enter (step:=step h h.length) (a:=.visit ((p+1)::k) r) (by exact read)
    have run := (first.seq (left (b::k) (true::r))).seq (right k _)
    apply Within.mono (u:=(p+1+1+(h.length-(p+1)+1)+1)+(tags x).length*(h.length+4)+(tags y).length*(h.length+4))
    · simpa only [tags,List.reverse_cons,List.reverse_append,List.append_assoc,List.singleton_append] using run
    · simp only [tags,List.length_cons,List.length_append,Nat.add_mul,Nat.one_mul]; omega

private theorem reversing (h : Heap) (r out : List Bool) :
    Within (step h h.length) (.reverse r out) (.halt (r.reverse++out)) (r.length+1) := by
  induction r generalizing out with
  | nil => exact Within.one rfl
  | cons a r ih =>
    simpa [List.reverse_cons,List.append_assoc] using
      (Within.enter (step:=step h h.length) (a:=.reverse (a::r) out) (by exact ih (a::out)))

theorem print {h p x} (ok : Ref h p x) : Within (step h h.length)
    (.visit [p] []) (.halt (tags x)) ((tags x).length*(h.length+5)+2) := by
  have v := visit ok [] []
  simp only [List.append_nil] at v
  have next := Within.single (step:=step h h.length) (.visit [] (tags x).reverse)
  have tail := reversing h (tags x).reverse []
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at tail
  exact ((v.seq next).seq tail).mono (by simp only [Nat.mul_add]; omega)

private theorem unary (n : Nat) :
    (tags (PrimitiveSource.nat n)).length = 2*n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [PrimitiveSource.nat,tags,ih]; omega

theorem tour_size {n : Nat} {tour : List Nat} (valid : tour.Perm (List.range n)) :
    (tags (PrimitiveSource.encode tour)).length ≤ (2*n+2)*n+1 := by
  have aux (xs : List Nat) (lim : ∀ a ∈ xs, a<n) :
      (tags (PrimitiveSource.list xs)).length ≤ (2*n+2)*xs.length+1 := by
    induction xs with
    | nil => simp [PrimitiveSource.list,tags]
    | cons a xs ih =>
      have lt := lim a (by simp)
      have rest := ih (fun v hv => lim v (by simp [hv]))
      change (tags (.pair (PrimitiveSource.nat a) (PrimitiveSource.list xs))).length ≤ _
      simp only [tags,List.length_cons,List.length_append,unary,Nat.mul_succ]; omega
  have lim : ∀ a ∈ tour, a<n := fun a ha => List.mem_range.mp (valid.subset ha)
  have sz := valid.length_eq
  simpa only [sz,List.length_range] using aux tour lim

end PrimitiveOutput
#print axioms PrimitiveOutput.print
#print axioms PrimitiveOutput.tour_size
