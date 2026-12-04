import PrimitiveHeap
namespace PrimitiveHeap
open PrimitiveTree OperationalTrace

def weight : Expr → Nat
  | .var i => i+2
  | .nil => 1
  | .pair a b => weight a+weight b+3
  | .left a | .right a => weight a+3
  | .ifNil a y z => weight a+weight y+weight z+2

private theorem index {env h ps xs} (r : Env h ps xs) (i : Nat) (k) :
    ∃ p, Ref h p (xs.getD i .nil) ∧ Within (step env)
      ⟨.index i ps,k,h,h.length⟩ ⟨.value p,k,h,h.length⟩ (i+1) := by
  induction r generalizing i with
  | nil =>
    exact ⟨0, by simpa [List.getD] using (Ref.nil : Ref h 0 .nil),
      (Within.one (by cases i <;> rfl)).mono (by omega)⟩
  | cons hd _ ih =>
    cases i with
    | zero => exact ⟨_, by simpa [List.getD] using hd, Within.one (by rfl)⟩
    | succ i =>
      obtain ⟨a,r,t⟩ := ih i
      exact ⟨a,by simpa [List.getD] using r,(Within.enter (by exact t)).mono (by omega)⟩

private theorem seek (env k h r a m) :
    Within (step env) ⟨.seek r m a,k,h,h.length⟩
      ⟨.scan r (m-a) h,k,h,h.length⟩ (a+1) := by
  induction a generalizing m with
  | zero => exact Within.one (by rfl)
  | succ a ih =>
    have t := Within.enter (step:=step env) (a:=⟨.seek r m (a+1),k,h,h.length⟩) (by exact ih m.pred)
    have e : m.pred-a=m-(a+1) := by rw [Nat.pred_eq_sub_one,Nat.sub_sub]; omega
    rw [e] at t
    exact t

private theorem scan (env k h r i cells a b) (found : cells[i]?=some (a,b)) :
    Within (step env) ⟨.scan r i cells,k,h,h.length⟩ ⟨.value (if r then b else a),k,h,h.length⟩ (i+1) := by
  induction i generalizing cells with
  | zero =>
    cases cells with
    | nil => simp at found
    | cons c cs => simp at found; subst c; exact Within.one (by rfl)
  | succ i ih =>
    cases cells with
    | nil => simp at found
    | cons c cs =>
      have t := ih cs (by simpa only [List.getElem?_cons_succ] using found)
      exact (Within.enter (step:=step env) (a:=⟨.scan r (i+1) (c::cs),k,h,h.length⟩) (by exact t)).mono (by omega)

private theorem project {h p x} (hp : Ref h p x) (env k) (r : Bool) :
    ∃ q, Ref h q (if r then x.right else x.left) ∧
      Within (step env) ⟨.value p,.project r :: k,h,h.length⟩ ⟨.value q,k,h,h.length⟩ (h.length+3) := by
  cases hp with
  | nil =>
    exact ⟨0, by cases r <;> exact .nil, (Within.one (by rfl)).mono (by omega)⟩
  | @pair p a b x y hp hl cell ha hb =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
    have s := seek env k h r (j+1) h.length
    have read := scan env k h r (h.length-(j+1)) h a b cell
    refine ⟨if r then b else a,by cases r <;> assumption,?_⟩
    exact (Within.enter (step:=step env) (a:=⟨.value (j+1),.project r::k,h,h.length⟩) (by exact s.seq read)).mono (by omega)

def Evaluates (e : Expr) : Prop :=
  ∀ {h ps xs} (valid : Env h ps xs) (k : List Frame) (B : Nat),
    h.length + weight e ≤ B →
    ∃ j p, Extends h j ∧ j.length ≤ h.length+weight e ∧ Ref j p (e.eval xs) ∧
      Within (step ps) ⟨.eval e,k,h,h.length⟩ ⟨.value p,k,j,j.length⟩ (weight e*(B+4))

private theorem evaluatesProject (e : Expr) (he : Evaluates e) (right : Bool) :
    Evaluates (if right then .right e else .left e) := by
  intro h ps xs env k B room
  have w : weight (if right then .right e else .left e) = weight e+3 := by cases right <;> rfl
  rw [w] at room ⊢
  obtain ⟨j,p,hj,size,ptr,tr⟩ := he env (.project right :: k) B (by omega)
  obtain ⟨q,hq,read⟩ := project ptr ps k right
  refine ⟨j,q,hj,by omega,by cases right <;> exact hq,?_⟩
  have first : step ps ⟨.eval (if right then .right e else .left e),k,h,h.length⟩ =
      ⟨.eval e,.project right :: k,h,h.length⟩ := by cases right <;> rfl
  exact (((Within.one first).seq tr).seq read).mono (by rw [Nat.add_mul]; omega)

private def chooseTree (t : Tree) (y z : Expr) := match t with | .nil => y | .pair _ _ => z

private theorem selects {h p x} (r : Ref h p x) (y z : Expr) :
    (match p with | 0 => y | _+1 => z) = chooseTree x y z := by
  cases r with
  | nil => rfl
  | pair pos _ _ _ _ => cases p with
    | zero => omega
    | succ => rfl

theorem evaluates (e : Expr) : Evaluates e := by
  induction e with
  | var i =>
    intro h ps xs env k B room
    obtain ⟨p,hp,tr⟩ := index (env:=ps) env i k
    refine ⟨h,p,.refl h,by simp [weight],hp,?_⟩
    have le : i+2 ≤ (i+2)*(B+4) := Nat.le_mul_of_pos_right _ (by omega)
    exact (Within.enter (step:=step ps) (a:=⟨.eval (.var i),k,h,h.length⟩) (by exact tr)).mono (by simp only [weight]; omega)
  | nil =>
    intro h ps xs env k B room
    exact ⟨h,0,.refl h,by simp [weight],.nil,(Within.one (by rfl)).mono (by simp [weight])⟩
  | pair a b ha hb =>
    intro h ps xs env k B room
    simp only [weight] at room ⊢
    obtain ⟨j,p,hj,sj,rp,ta⟩ := ha env (.pairLeft b :: k) B (by omega)
    obtain ⟨l,q,jl,sl,rq,tb⟩ := hb (env.keep hj) (.pairRight p :: k) B (by omega)
    let c : Cell := (p,q)
    have newref : Ref (c::l) (l.length+1) (.pair (a.eval xs) (b.eval xs)) :=
      .pair (by omega) (by simp) (by simp [c]) ((jl.keep rp).extend c) (rq.extend c)
    refine ⟨c::l,l.length+1,.push (hj.trans jl) c,by simp; omega,newref,?_⟩
    have t1 := (Within.single (step:=step ps) (⟨.eval (.pair a b),k,h,h.length⟩ : State)).seq ta
    have mid : step ps ⟨.value p,.pairLeft b::k,j,j.length⟩ = ⟨.eval b,.pairRight p::k,j,j.length⟩ := by cases p <;> rfl
    have last : step ps ⟨.value q,.pairRight p::k,l,l.length⟩ = ⟨.value (l.length+1),k,c::l,(c::l).length⟩ := by cases q <;> rfl
    exact ((((t1.seq (Within.one mid)).seq tb).seq (Within.one last))).mono (by simp only [Nat.add_mul]; omega)
  | left e ih => exact evaluatesProject e ih false
  | right e ih => exact evaluatesProject e ih true
  | ifNil a y z ha hy hz =>
    intro h ps xs env k B room
    simp only [weight] at room ⊢
    obtain ⟨j,p,hj,sj,rp,ta⟩ := ha env (.choose y z :: k) B (by omega)
    let target := chooseTree (a.eval xs) y z
    have wh : weight target ≤ weight y + weight z := by dsimp [target, chooseTree]; split <;> omega
    have ht : Evaluates target := by dsimp [target, chooseTree]; split <;> assumption
    obtain ⟨l,q,jl,sl,rq,tb⟩ := ht (env.keep hj) k B (by omega)
    have eq : (Expr.ifNil a y z).eval xs = target.eval xs := by cases hax : a.eval xs <;> simp [Expr.eval,target,hax,chooseTree]
    refine ⟨l,q,hj.trans jl,by omega,eq ▸ rq,?_⟩
    have dispatch : step ps ⟨.value p,.choose y z :: k,j,j.length⟩ =
      ⟨.eval target,k,j,j.length⟩ := by
      have sel := selects rp y z
      cases p <;> simp only [step] <;> dsimp only at sel <;> rw [sel] <;> rfl
    have t1 := (Within.single (step:=step ps) (⟨.eval (.ifNil a y z),k,h,h.length⟩ : State)).seq ta
    have whm := Nat.mul_le_mul_right (B+4) wh
    exact ((t1.seq (Within.one dispatch)).seq tb).mono (by simp only [Nat.add_mul] at *; omega)

end PrimitiveHeap
#print axioms PrimitiveHeap.evaluates
