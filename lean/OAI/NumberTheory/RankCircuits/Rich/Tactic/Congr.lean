module
public import OAI.NumberTheory.RankCircuits.Rich.Tactic.Knotted
public import OAI.NumberTheory.RankCircuits.Rich.Tactic.Rules

public meta section

namespace OAI.NumberTheory.RankCircuits.NSA.RichMeta
open Lean Meta Elab

namespace Knot

/-!
Given a `Knotted` goal, relate two symbolic indices `i` and `j`. Reason
by congruence on a target expression (in `i`), establishing HEq with its
twin (the same expression in `j`) on-kernel.

Open binders when needed. This extends a `Twins` context with a left
variable, a twin of it, and evidence of HEq. Auxiliary goals at subterms:
the same on-kernel HEq, now quantified over some of these triples. We hand
the auxiliary goals back into search:

* Trimmed to the binding context actually needed, to help memoization.
* With no bindings needed, it is a `Knotted` goal for ordinary search.
* When open, come directly back here for more congruence.

Thus, we can stop recursion even *under* binders when hitting a subterm
closed (over `i`) with `Knotted` provable by other means, e.g. a known
petit atom.

We try to take large steps for constant-headed applications using Lean's
hcongr. Also allow one application at a time (requiring also congruence
of the codomain family). The latter handles varying head, atom prefixes,
elimination-dependent arity (in each case subject to search being
able to prove any auxiliary premises).
-/

structure Entry where
  x : Expr
  y : Expr
  h : Expr
  ty : Expr
  deriving Inhabited

structure Twins where
  i : Expr
  j : Expr
  idx : Expr
  obj : Expr
  u : Level
  vars : Array Entry := #[]
  deriving Inhabited

namespace Twins

variable (w : Twins)

def dup (e : Expr) : Expr :=
  e.replaceFVars ((w.vars.map (·.x)).push w.i) ((w.vars.map (·.y)).push w.j)

def left (e : Expr) : Bool :=
  !(e.containsFVar w.j.fvarId! || w.vars.any fun z =>
    e.containsFVar z.y.fvarId! || e.containsFVar z.h.fvarId!)

/-- Keep just variables needed by a left subexpression and its type. -/
def trim (ty e : Expr) : Twins := Id.run do
  let (_,vs) := w.vars.foldr (fun z (es,vs) =>
    if es.any (·.containsFVar z.x.fvarId!) then (z.ty::es,z::vs) else (es,vs)) ([e,ty],[])
  return { w with vars := vs.toArray }

def args : Array Expr :=
  w.vars.flatMap fun z => #[z.x,z.y,z.h]

def heq (v : Level) (ty e : Expr) : Expr :=
  mkApp4 (mkConst ``HEq [v]) ty e (w.dup ty) (w.dup e)

def family (e : Expr) : Expr :=
  mkLambda `i .default w.idx (e.abstract #[w.i])

def both (e : Expr) : Expr :=
  mkLambda `i .default w.idx (mkLambda `j .default w.idx (e.abstract #[w.i,w.j]))

end Twins

def lam (xs : Array Expr) (r : Expr) (pi := false) : MetaM Expr := do
  let mut pre := #[]
  let mut bs := []
  for x in xs do
    let d ← x.fvarId!.getDecl
    bs := (d.userName,d.type.abstract pre)::bs
    pre := pre.push x
  return bs.foldl (fun b (n,d) => (if pi then mkForall else mkLambda) n .default d b) (r.abstract xs)

/-- A needed auxiliary result in one application of congruence. To
prove an on-kernel statement it suffices to prove a pointwise implication
from all `eqn` statements (in the `i,j` context), and prove each on-kernel
`goal` (outside the `i,j` context). Placeholder `hole : eqn` is simply
a fresh fvar, abstracted during `package` (not declared). -/
structure Premise where
  goal : Expr
  eqn : Expr
  hole : Expr

abbrev Builder := StateT (Array Premise) MetaM

def canon (w : Twins) (e : Expr) : MetaM Expr := do
  canonProj w.idx (← betaHead e)

def easy? (w : Twins) (e ty : Expr) (v : Level) : MetaM (Option Expr) := do
  if let some z := w.vars.find? (·.x == e) then return some z.h
  let t := w.dup e
  if t == e then return some (mkApp2 (mkConst ``HEq.refl [v]) ty e)
  if (← normalizeLevel v).isZero then
    return some (mkApp4 (mkConst ``proof) ty (w.dup ty) e t)
  return none

/-- A recursive premise. -/
def seek (w : Twins) (e : Expr) : Builder Expr := do
  let e ← canon w e
  let ty ← inferType e
  let v ← getLevel ty
  if let some h ← easy? w e ty v then return h
  let w := w.trim ty e
  let eqn ← lam w.args (w.heq v ty e) true

  if let some p := (← get).find? (·.eqn == eqn) then
    return mkAppN p.hole w.args

  let goal :=
    if w.vars.isEmpty then
      mkApp3 (mkConst ``Knotted [w.u,v]) w.obj (w.family ty) (w.family e)
    else mkApp2 (mkConst ``Open [w.u]) w.obj (w.both eqn)
  let hole := mkFVar (← mkFreshFVarId)
  modify (·.push ⟨goal,eqn,hole⟩)
  return mkAppN hole w.args

/-- Recurse under an additional binder. -/
def under (w : Twins) (d b : Expr) : Builder Expr :=
  withLocalDeclD `x d fun x =>
  withLocalDeclD `y (w.dup d) fun y => do
    withLocalDeclD `h (← mkHEq x y) fun h => do
      lam #[x,y,h] (← seek { w with vars := w.vars.push ⟨x,y,h,d⟩ } (b.instantiate1 x))

def domArgs (w : Twins) (name : Name) (d b : Expr) : MetaM Expr := do
  let u ← getLevel d
  let v ← withLocalDeclD `x d fun x => getLevel (b.instantiate1 x)
  let c := mkLambda `x .default d b
  return mkApp4 (mkConst name [u,v]) d (w.dup d) c (w.dup c)

def single (w : Twins) (e : Expr) : Builder (Option Expr) := do
  let a ← inferType e
  let v ← getLevel a
  if let some h ← easy? w e a v then return h
  match e with
  | .app f x =>
    let .forallE _ d b _ ← whnf (← inferType f) | failure
    let start ← domArgs w ``applyEq d b
    return mkAppN start #[f,w.dup f,x,w.dup x,← seek w f,← seek w x,← under w d b]
  | .forallE _ d b _ =>
    let start ← domArgs w ``piEq d b
    return mkApp2 start (← seek w d) (← under w d b)
  | .lam _ d b _ =>
    let .forallE _ _ c _ ← whnf a | failure
    let start ← domArgs w ``lambdaEq d c
    return mkApp4 start e (w.dup e) (← seek w d) (← under w d b)
  | _ => return none

def spine (w : Twins) (e : Expr) : Builder (Option Expr) := do
  unless e.isApp do return none
  let ty ← inferType e
  if let some h ← easy? w e ty (← getLevel ty) then return h
  let g := e.getAppFn
  unless w.dup g == g do return none
  let args := e.getAppArgs
  let some k := args.findIdx? (fun x => w.dup x != x) | return none
  let f := mkAppN g (args.extract 0 k)
  let xs := args.extract k

  let thm ← mkHCongrWithArity f xs.size
  let mut p := thm.proof
  for x in xs, kind in thm.argKinds do
    let y := w.dup x
    let mut h ← seek w x
    match kind with
    | .heq => pure ()
    | .eq =>
      let ty ← inferType x
      h := mkApp4 (mkConst ``eq_of_heq [← getLevel ty]) ty x y h
    | _ => return none
    p := mkApp3 p x y h
  return some p

/-- Assemble the on-kernel implication and feed it all premises. -/
def package (w : Twins) (prems : Array Premise) (final r : Expr) : Expr := Id.run do
  let f := prems.foldr (fun p g => mkLambda `h .default p.eqn g) (r.abstract (prems.map (·.hole)))
  let (feeds,R) := prems.foldr (fun p (feeds,R) =>
    let feed := mkApp3 (mkConst ``plug [w.u]) w.obj (w.both p.eqn) (w.both R)
    (feed::feeds, mkForall `h .default p.eqn R)) ([],final)

  let mut result := mkApp3 (mkConst ``OnKernel.all [w.u]) w.obj (w.both R) (w.both f)
  for feed in feeds, k in [:feeds.length] do
    result := mkApp2 feed result (.bvar (prems.size-1-k))
  return prems.foldr (fun p b => mkLambda `h .default p.goal b) result

abbrev Method := Twins → Expr → Builder (Option Expr)

def build (k : Method) (w : Twins) (point eqn : Expr) : MetaM (Option Plan) := do
  let (some r,prems) ← k w point #[] | return none
  let result := package w prems eqn (← lam w.args r)
  return some ⟨← freeze result,prems.size⟩

def closed? (goal : Expr) (g : Family) (k : Method) : MetaM (Option Plan) := do
  let [u,v] := goal.getAppFn.constLevels! | return none
  let #[obj,t,_] := goal.getAppArgs | return none
  withLocalDeclD `i g.idx fun i => withLocalDeclD `j g.idx fun j => do
    let w : Twins := { i,j,idx := g.idx,obj,u }
    let e := g.point.instantiate1 i
    build k w e (w.heq v (mkApp t i) e)

def opened? (goal : Expr) (k : Method) : MetaM (Option Plan) := do
  let [u] := goal.getAppFn.constLevels! | return none
  let #[obj,r] := goal.getAppArgs | return none
  let idx ← indexType r
  withLocalDeclD `i idx fun i => withLocalDeclD `j idx fun j => do
    let eqn ← betaHead (mkApp2 r i j)
    forallTelescope eqn fun zs q => do
      unless zs.size % 3 == 0 do return none
      let mut w : Twins := { i,j,idx,obj,u }
      for l in [:zs.size:3] do
        let (x,y,h) := (zs[l]!,zs[l+1]!,zs[l+2]!)
        let d ← inferType x
        unless w.left d && (← inferType y) == w.dup d do return none
        let t ← inferType h
        unless t.getAppFn.constName? == some ``HEq &&
          t.getAppArgs == #[d,x,w.dup d,y] do return none
        w := { w with vars := w.vars.push ⟨x,y,h,d⟩ }
      unless q.getAppFn.constName? == some ``HEq do return none
      let #[a,e,b,f] := q.getAppArgs | return none
      unless w.left a && w.left e && b == w.dup a && f == w.dup e do return none
      build k w e eqn

def methods (run? : Method → MetaM (Option Plan)) : List Candidate :=
  [⟨701,"small-kernel spine",run? spine⟩,⟨700,"small-kernel congruence",run? single⟩]
