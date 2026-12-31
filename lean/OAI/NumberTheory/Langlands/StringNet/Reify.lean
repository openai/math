module

public import OAI.NumberTheory.Langlands.StringNet.Under

/-!
# String tactic internals: reified form

Both sides inhabit one program. Objects carry *plans* for decomposition into
tensor/TFun expressions over atomic objects. They needn't be syntactically
explicit in input arrows. While parsing we solve first-order unification
constraints for these plans:

* morphism heads force constructors;
* composition, root equality and gate sharing force equalities.

This way the two sides (and each intermediate seam) interpret edge labels
consistently despite object aliases. Finally we fill any remaining *scalar*
pieces visible syntactically.
-/

public meta section

namespace OAI.NumberTheory.Langlands.StringNet.Reify

open Lean Meta

/-! Category and scoped-functor metadata. -/

structure Cat where
  u : Level
  val : Expr
  inst : Expr
  deriving Inhabited, BEq

def Cat.semi (c : Cat) : Expr :=
  mkApp2 (mkConst ``Tensor.toSemTensor [c.u]) c.val c.inst

def Cat.tensorHead (c : Cat) (name : Name) : Expr :=
  mkApp2 (mkConst name [c.u]) c.val c.inst

def Cat.semiHead (c : Cat) (name : Name) : Expr :=
  mkApp2 (mkConst name [c.u]) c.val c.semi

def Cat.arrowHead (c : Cat) (name : Name) : Expr :=
  mkApp (mkConst name [c.u]) c.val

def Cat.one (c : Cat) : Expr := c.tensorHead ``tUnit

def Cat.pair (c : Cat) (x y : Expr) : Expr := mkApp2 (c.semiHead ``SemTensor.tObj) x y

/-- Project the isomorphism.arrow, using endpoints in *base* orientation. -/
def Cat.proj (c : Cat) (x y a : Expr) (rev : Bool) : Expr :=
  mkApp3 (c.arrowHead (if rev then ``IsoA.inv else ``IsoA.hom)) x y a

structure Fn where
  src : Cat
  tgt : Cat
  val : Expr
  deriving Inhabited, BEq

namespace Fn

def root (c : Cat) : Fn := ⟨c, c, c.tensorHead ``TFun.id⟩

/-- Append inner functor to a stack. -/
def push (s f : Fn) : Fn :=
  ⟨f.src, s.tgt, mkAppN (mkConst ``TFun.seq [f.src.u, s.src.u, s.tgt.u])
    #[f.src.val, s.src.val, s.tgt.val, f.src.inst, s.src.inst, s.tgt.inst, f.val, s.val]⟩

private def head (f : Fn) (name : Name) : Expr :=
  mkApp2 (mkConst name [f.src.u, f.tgt.u]) f.src.val f.tgt.val

def tensorHead (f : Fn) (name : Name) : Expr :=
  mkApp3 (f.head name) f.src.inst f.tgt.inst f.val

def st (f : Fn) : Expr := f.tensorHead ``TFun.toSTFun

def semiHead (f : Fn) (name : Name) : Expr :=
  mkApp3 (f.head name) f.src.semi f.tgt.semi f.st

def af (f : Fn) : Expr := f.semiHead ``STFun.toAF

def obj (f : Fn) (x : Expr) : Expr := mkApp2 (f.head ``AF.obj) f.af x

def map (f : Fn) (x y g : Expr) : Expr := mkApp4 (f.head ``AF.map) f.af x y g

end Fn

/-! Program form -/

abbrev Var := Nat      -- plan variable
abbrev InstrId := Nat
abbrev Color := Nat    -- atom index

inductive Split
  | hole
  | one
  | pair (x y : Var)
  | map (f : Fn) (x : Var)
  deriving Inhabited

structure Shape where
  scope : Fn
  raw : Expr
  split : Split
  deriving Inhabited

structure Plan extends Shape where
  size : Nat  -- unfolded nodes
  arity : Nat -- wires
  deriving Inhabited

inductive Structural
  | assoc (x y z : Var)
  | braid (x y : Var)
  | lunit (x : Var)
  | runit (x : Var)
  | mul (f : Fn) (x y : Var)
  | unit (f : Fn)
  deriving Inhabited

inductive Op
  | id
  | atom (color : Color)
  | seq (a b : InstrId)
  | tensor (a b : InstrId)
  | map (f : Fn) (a : InstrId)
  | structural (rev : Bool) (data : Structural)
  deriving Inhabited

structure Instr where
  src : Var
  tgt : Var
  op : Op
  deriving Inhabited

structure Atom where
  src : Var
  tgt : Var
  val : Expr
  deriving Inhabited

structure Program where
  plans : Array Plan
  atoms : Array Atom
  code : Array Instr
  left : InstrId
  right : InstrId

/-! Reification state -/

structure Config where
  funs : Array Fn
  /-- For matching hints and identifying atoms -/
  transparency : TransparencyMode

structure Node extends Shape where
  parent : Var
  deriving Inhabited

structure State where
  nodes : Array Node := #[]
  atoms : Array Atom := #[]
  code : Array Instr := #[]

abbrev M := ReaderT Config (StateRefT State MetaM)

def shape (v : Var) : M Shape := do return (← get).nodes[v]!.toShape

private def fresh (s : Fn) (x : Expr) (sp : Split) : M Var := do
  let v := (← get).nodes.size
  modify fun st => { st with nodes := st.nodes.push ⟨⟨s, x, sp⟩, v⟩ }
  return v

def slot (s : Fn) (x : Expr) : M Var := fresh s x .hole

def one (s : Fn) : M Var := fresh s s.src.one .one

def pair (x y : Var) : M Var := do
  let a ← shape x
  fresh a.scope (a.scope.src.pair a.raw (← shape y).raw) (.pair x y)

def mapVar (s f : Fn) (x : Var) : M Var := do
  fresh s (f.obj (← shape x).raw) (.map f x)

private def link (v w : Var) : M Unit :=
  modify fun st => { st with nodes := st.nodes.modify v ({ · with parent := w }) }

private def find (v : Var) : M Var := do
  let mut x := v
  let mut trail := #[]
  repeat
    let p := (← get).nodes[x]!.parent
    if p == x then break
    trail := trail.push x
    x := p
  for y in trail do link y x
  return x

/-- Merge *before* descending. Thus mutually recursive constraints don't loop;
the occurs check is deferred to the final unfolding pass. -/
partial def unify (x y : Var) : M Unit := withIncRecDepth do
  let x ← find x
  let y ← find y
  if x == y then return
  let a ← shape x
  let b ← shape y
  unless a.scope == b.scope do throwError "internal scope mismatch"
  unless a.raw == b.raw || (← isDefEq a.raw b.raw) do
    throwError "wire objects not definitionally equal:{indentExpr a.raw}\nand{indentExpr b.raw}"
  match a.split, b.split with
  | .hole, _ => link x y
  | _, .hole => link y x
  | .one, .one => link x y
  | .pair i j, .pair k l =>
    link x y
    unify i k
    unify j l
  | .map f i, .map g j =>
    unless f == g do throwError "conflicting functor hints on{indentExpr a.raw}"
    link x y
    unify i j
  | _, _ =>
    throwError "conflicting decompositions of wire object{indentExpr a.raw}"

def instr (id : InstrId) : M Instr := do return (← get).code[id]!

def emit (src tgt : Var) (op : Op) : M InstrId := do
  let i := (← get).code.size
  modify fun st => { st with code := st.code.push ⟨src, tgt, op⟩ }
  return i

def emitAtom (s : Fn) (x y g : Expr) : M InstrId := do
  let a ← slot s x
  let b ← slot s y
  let transparency := (← read).transparency
  for i in [: (← get).atoms.size] do
    let t := (← get).atoms[i]!
    if (← shape t.src).scope == s then
      if t.val == g || (← withTransparency transparency <| isDefEq t.val g) then
        unify t.src a
        unify t.tgt b
        return ← emit a b (.atom i)
  let i := (← get).atoms.size
  modify fun st => { st with atoms := st.atoms.push ⟨a, b, g⟩ }
  emit a b (.atom i)

def head (e : Expr) : Expr := e.consumeMData.headBeta.consumeMData

def same (a b : Expr) : MetaM Bool :=
  if a == b then pure true else isDefEq a b

/-- Match a functor head (at the chosen projection) and ensure we can use
the hint at the current scope. -/
def hint? (s : Fn) (src raw : Expr) (proj : Fn → Expr) : M (Option Fn) := do
  let cfg ← read
  for f in cfg.funs do
    if ← withTransparency cfg.transparency (same raw (proj f)) then
      if (← same f.src.val src) && (← same f.tgt.val s.src.val) &&
          (← same f.tgt.inst s.src.inst) then
        return some { f with tgt := s.src }
  return none

/-- Fill a syntactically scalar shape. -/
private partial def scalar? (s : Fn) (x : Expr) : M (Option Var) := withIncRecDepth do
  checkSystem "strings"
  let unit? c inst : M (Option Var) := do
    if (← same s.src.val c) && (← same s.src.inst inst) then
      return some (← one s)
    return none
  match_expr head x with
  | tUnit c inst => unit? c inst
  | Tensor.tUnit c inst => unit? c inst
  | SemTensor.tObj c inst a b =>
    if (← same s.src.val c) && (← same s.src.semi inst) then
      let some i ← scalar? s a | return none
      let some j ← scalar? s b | return none
      return some (← pair i j)
    return none
  | AF.obj src tgt g a =>
    if let some f ← hint? s src g Fn.af then
      if ← same tgt s.src.val then
        let some i ← scalar? (s.push f) a | return none
        return some (← mapVar s f i)
    return none
  | _ => return none

private inductive Cache
  | todo
  | visiting
  | done (p : Plan)
  deriving Inhabited

private partial def solve (v : Var) : StateT (Array Cache) M Plan := Meta.withIncRecDepth do
  let v ← find v
  let a ← shape v
  match (← get)[v]! with
  | .done p => return p
  | .visiting => throwError "cyclic decomposition of wire object{indentExpr a.raw}"
  | .todo =>
    modify (·.set! v .visiting)
    let c := a.scope.src
    let (raw, size, arity) ← match a.split with
      | .hole => pure (a.raw, 1, 1)
      | .one => pure (c.one, 1, 0)
      | .pair x y =>
        let p ← solve x
        let q ← solve y
        pure (c.pair p.raw q.raw, p.size + q.size + 1, p.arity + q.arity)
      | .map f x =>
        let p ← solve x
        pure (f.obj p.raw, p.size + 1, p.arity)
    if size > 20000 then throwError "wire decomposition too large"
    let p : Plan := ⟨{ a with raw := raw }, size, arity⟩
    modify (·.set! v (.done p))
    return p

def finish (left right : InstrId) : M Program := do
  let l ← instr left
  let r ← instr right
  unify l.src r.src
  unify l.tgt r.tgt
  for v in [: (← get).nodes.size] do
    if let .hole := (← shape (← find v)).split then
      let a ← shape v
      if let some w ← scalar? a.scope a.raw then unify v w
  let n := (← get).nodes.size
  let plans ← ((Array.range n).mapM solve).run' (.replicate n .todo)
  return ⟨plans, (← get).atoms, (← get).code, left, right⟩

end OAI.NumberTheory.Langlands.StringNet.Reify
