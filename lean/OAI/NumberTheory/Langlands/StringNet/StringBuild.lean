module

public import OAI.NumberTheory.Langlands.StringNet.Reify.Match

/-!
# String tactic internals: proof generation

Build scoped `Run` proofs on both sides, plus freshness for the left side's
labels. We emit canonical expressions from plans, rather than preserving
input syntax, to minimize intermediate conversion checks.

List permutation proofs by divide and conquer (`Deal`).
-/

namespace OAI.NumberTheory.Langlands.StringNet

public section

variable {α : Type*}

def Deal (l a b : List α) : Prop := l.Perm (a ++ b)

theorem Deal.nil : Deal (α := α) [] [] [] := .refl []

theorem Deal.left (x : α) (l a b : List α) (p : Deal l a b) :
    Deal (x :: l) (x :: a) b :=
  List.Perm.cons x p

theorem Deal.right (x : α) (l a b : List α) (p : Deal l a b) :
    Deal (x :: l) a (x :: b) :=
  (List.Perm.cons x p).trans List.perm_middle.symm

theorem Deal.join (l a b r c d : List α) (p : Deal l a b) (q : Deal r c d)
    (h : a.Perm c) (k : b.Perm d) : l.Perm r :=
  List.Perm.trans p ((h.append k).trans (List.Perm.symm q))

end

meta section

namespace Reify

open Lean Meta

/-! Low-level expressions -/

private def Cat.listHead (c : Cat) (name : Name) : Expr :=
  mkApp (mkConst name [c.u]) (c.tensorHead ``Gate)

private def Cat.nil (c : Cat) : Expr := c.listHead ``List.nil

private def Cat.cons (c : Cat) (x xs : Expr) : Expr :=
  mkApp2 (c.listHead ``List.cons) x xs

private def num (n : Nat) : Expr := mkRawNatLit n

/-- Common prefix of scoped declarations. -/
private def Fn.pre (s : Fn) (name : Name) (extra : List Level) : Expr :=
  mkAppN (mkConst name (s.tgt.u :: s.src.u :: extra))
    #[s.tgt.val, s.tgt.inst, s.src.val, s.src.inst, s.val]

private def Fn.call (s : Fn) (name : Name) (args : Array Expr := #[]) : Expr :=
  mkAppN (s.pre name []) args

private def Fn.callMap (s f : Fn) (name : Name) (args : Array Expr := #[]) : Expr :=
  mkAppN (mkApp3 (s.pre name [f.src.u]) f.src.val f.src.inst f.val) args

/-! Permutation proof -/

private structure Cut where
  whole : Expr
  left : Expr
  right : Expr
  proof : Expr

private def cut (c : Cat) (cells : Array Expr) (mid : Nat) (is : Array Nat) : Cut :=
  is.foldr (init := ⟨c.nil, c.nil, c.nil, c.listHead ``Deal.nil⟩) fun i d =>
    let x := cells[i]!
    let l := c.cons x d.whole
    let step name := mkAppN (c.listHead name) #[x, d.whole, d.left, d.right, d.proof]
    if i < mid then ⟨l, c.cons x d.left, d.right, step ``Deal.left⟩
    else ⟨l, d.left, c.cons x d.right, step ``Deal.right⟩

private partial def perm (c : Cat) (cells : Array Expr) (lo : Nat) (is js : Array Nat) :
    MetaM Expr := withIncRecDepth do
  checkSystem "strings"
  if is == js then
    let l := is.foldr (init := c.nil) fun i => c.cons cells[i]!
    return mkApp (c.listHead ``List.Perm.refl) l
  let half := is.size / 2
  if half == 0 then throwError "internal permutation error"
  let mid := lo + half
  let p := cut c cells mid is
  let q := cut c cells mid js
  let h ← perm c cells lo (is.take half) (js.filter (· < mid))
  let k ← perm c cells mid (is.drop half) (js.filter (mid ≤ ·))
  return mkAppN (c.listHead ``Deal.join)
    #[p.whole, p.left, p.right, q.whole, q.left, q.right, p.proof, q.proof, h, k]

/-! Slots -/

private structure End where
  x : Expr -- object
  e : Expr -- slot
  deriving Inhabited

private def Fn.one (s : Fn) : End :=
  ⟨s.src.one, s.call ``Slot.one⟩

private def Fn.pair (s : Fn) (u v : End) : End :=
  ⟨s.src.pair u.x v.x, s.call ``Slot.pair #[u.x, v.x, u.e, v.e]⟩

private def Fn.wrap (s f : Fn) (u : End) : End :=
  ⟨f.obj u.x, s.callMap f ``Slot.map #[u.x, u.e]⟩

private partial def slotExpr (p : Program) (v : Var) (ls : Labels) (i : Nat := 0) :
    MetaM End := withIncRecDepth do
  checkSystem "strings"
  let a := p.plan v
  let s := a.scope
  match a.split with
  | .hole => return ⟨a.raw, s.call ``Slot.leaf #[a.raw, num ls[i]!]⟩
  | .one => return s.one
  | .pair x y =>
    return s.pair (← slotExpr p x ls i) (← slotExpr p y ls (i + (p.plan x).arity))
  | .map f x => return s.wrap f (← slotExpr p x ls i)

private partial def segment (p : Program) (v : Var) (i : Nat) :
    MetaM (End × Expr) := withIncRecDepth do
  checkSystem "strings"
  let a := p.plan v
  let s := a.scope
  let k := i + a.arity
  match a.split with
  | .hole =>
    let args := #[a.raw, num i]
    return (⟨a.raw, s.call ``Slot.leaf args⟩, s.call ``Seg.leaf args)
  | .one => return (s.one, s.call ``Seg.one #[num i])
  | .pair x y =>
    let j := i + (p.plan x).arity
    let (u, h) ← segment p x i
    let (w, h') ← segment p y j
    return (s.pair u w, s.call ``Seg.pair #[u.x, w.x, u.e, w.e, num i, num j, num k, h, h'])
  | .map f x =>
    let (u, h) ← segment p x i
    return (s.wrap f u, s.callMap f ``Seg.map #[u.x, u.e, num i, num k, h])

/-! Structural maps -/

private structure Move where
  src : End
  tgt : End
  iso : Expr
  proof : Expr

/-- `ls` are the inputs in the base orientation of the move. -/
private def move (p : Program) (s : Fn) (ls : Labels) : Structural → MetaM Move
  | .assoc x y z => do
    let i := (p.plan x).arity
    let u ← slotExpr p x ls
    let v ← slotExpr p y ls i
    let w ← slotExpr p z ls (i + (p.plan y).arity)
    return ⟨s.pair (s.pair u v) w, s.pair u (s.pair v w),
      mkApp3 (s.src.semiHead ``SemTensor.tAssoc) u.x v.x w.x,
      s.call ``Rule.assoc #[u.x, v.x, w.x, u.e, v.e, w.e]⟩
  | .braid x y => do
    let u ← slotExpr p x ls
    let v ← slotExpr p y ls (p.plan x).arity
    return ⟨s.pair u v, s.pair v u, mkApp2 (s.src.semiHead ``SemTensor.tBraid) u.x v.x,
      s.call ``Rule.braid #[u.x, v.x, u.e, v.e]⟩
  | .lunit x => do
    let u ← slotExpr p x ls
    return ⟨s.pair s.one u, u, mkApp (s.src.tensorHead ``Tensor.tLUnit) u.x,
      s.call ``Rule.lunit #[u.x, u.e]⟩
  | .runit x => do
    let u ← slotExpr p x ls
    return ⟨s.pair u s.one, u, mkApp (s.src.tensorHead ``Tensor.tRUnit) u.x,
      s.call ``Rule.runit #[u.x, u.e]⟩
  | .mul f x y => do
    let u ← slotExpr p x ls
    let v ← slotExpr p y ls (p.plan x).arity
    return ⟨s.pair (s.wrap f u) (s.wrap f v), s.wrap f ((s.push f).pair u v),
      mkApp2 (f.semiHead ``STFun.mul) u.x v.x,
      s.callMap f ``Rule.mul #[u.x, v.x, u.e, v.e]⟩
  | .unit f =>
    return ⟨s.one, s.wrap f (s.push f).one, f.tensorHead ``TFun.unit, s.callMap f ``Rule.unit⟩

/-! Arrow runs -/

private structure Result where
  src : End
  tgt : End
  val : Expr
  gates : Expr
  proof : Expr
  deriving Inhabited

private def gateArgs (u v : End) (f : Expr) : Array Expr := #[u.x, v.x, u.e, v.e, f]

private partial def run (p : Program) (m : Match) (id : InstrId) (tail : Expr) :
    MetaM Result := withIncRecDepth do
  checkSystem "strings"
  let a := p.code[id]!
  let s := (p.plan a.src).scope
  let ls := m.ports[id]!
  match a.op with
  | .id =>
    let u ← slotExpr p a.src ls.inputs
    return ⟨u, u, mkApp (s.src.arrowHead ``aid) u.x, tail,
      s.call ``Run.id #[u.x, u.e, tail]⟩
  | .atom color =>
    let u ← slotExpr p a.src ls.inputs
    let v ← slotExpr p a.tgt ls.outputs
    let f := p.atoms[color]!.val
    let args := gateArgs u v f
    return ⟨u, v, f, s.tgt.cons (s.call ``cell args) tail, s.call ``Run.gate (args.push tail)⟩
  | .seq i j =>
    let ⟨_, w, g, k, h'⟩ ← run p m j tail
    let ⟨u, v, f, l, h⟩ ← run p m i k
    return ⟨u, w, mkAppN (s.src.arrowHead ``Mor.seq) #[u.x, v.x, w.x, f, g], l,
      s.call ``Run.seq #[u.x, v.x, w.x, u.e, v.e, w.e, f, g, l, k, tail, h, h']⟩
  | .tensor i j =>
    let ⟨w, z, g, k, h'⟩ ← run p m j tail
    let ⟨u, v, f, l, h⟩ ← run p m i k
    return ⟨s.pair u w, s.pair v z,
      mkAppN (s.src.semiHead ``SemTensor.tMap) #[u.x, v.x, w.x, z.x, f, g], l,
      s.call ``Run.tensor #[u.x, v.x, w.x, z.x, u.e, v.e, w.e, z.e, f, g, l, k, tail, h, h']⟩
  | .map f i =>
    let ⟨u, v, g, l, h⟩ ← run p m i tail
    return ⟨s.wrap f u, s.wrap f v, f.map u.x v.x g, l,
      s.callMap f ``Run.map #[u.x, v.x, u.e, v.e, g, l, tail, h]⟩
  | .structural rev data =>
    let ⟨u, v, e, h⟩ ← move p s (if rev then ls.outputs else ls.inputs) data
    return ⟨if rev then v else u, if rev then u else v, s.src.proj u.x v.x e rev, tail,
      s.call (if rev then ``Rule.inv else ``Rule.hom) #[u.x, v.x, u.e, v.e, e, h, tail]⟩

/-- Cells in left order; Clean starting at i. Left atoms are in program order. -/
private def clean (p : Program) (m : Match) (c : Cat) (i : Nat) :
    MetaM (Array Expr × Expr) := do
  let mut next := i
  let mut cells := #[]
  let mut steps := #[]
  for id in [:p.left + 1] do
    let a := p.code[id]!
    if let .atom color := a.op then
      let t := p.plan a.tgt
      let s := t.scope
      let j := next + t.arity
      let u ← slotExpr p a.src m.ports[id]!.inputs
      let (v, h) ← segment p a.tgt next
      let args := gateArgs u v p.atoms[color]!.val
      let g := s.call ``cell args
      cells := cells.push g
      steps := steps.push (g, mkApp2 (s.call ``Clean.addCell args) (num next) (num j), h)
      next := j
  let nil := mkApp (c.tensorHead ``Clean.nil) (num next)
  let (_, proof) := steps.foldr (init := (c.nil, nil)) fun (g, step, h) (l, k) =>
    (c.cons g l, mkApp3 step l h k)
  return (cells, proof)

public def prove (p : Program) : MetaM Expr := do
  let m ← matchProgram p
  let src := p.code[p.left]!.src
  let t := p.plan src
  let c := t.scope.tgt
  let (_, seg) ← segment p src 0
  let (cells, clean) ← clean p m c t.arity
  let hp ← perm c cells 0 (Array.range cells.size) m.perm
  let ⟨u, v, f, l, h⟩ ← run p m p.left c.nil
  let ⟨_, _, g, r, k⟩ ← run p m p.right c.nil
  return mkAppN (c.tensorHead ``Run.finish)
    #[u.x, v.x, u.e, v.e, f, g, l, r, num t.arity, h, k, hp, seg, clean]

end Reify
end
end OAI.NumberTheory.Langlands.StringNet
