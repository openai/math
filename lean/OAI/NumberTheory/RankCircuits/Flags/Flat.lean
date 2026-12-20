module
public import OAI.NumberTheory.RankCircuits.Flags.Joint

public section

namespace OAI.NumberTheory.RankCircuits
namespace Arena.Joint

open NSA
variable {g : Scale} {A : Arena g} {V : A.Obj} {X Y : V.Pt} (j : X.Apt Y)

theorem peel (q : g.R → g.R → Prop) {p} (hp : j.AE p) :
    j.AE (fun x y => p x y → q x y) → j.AE q :=
  j.mp hp

theorem last (q : g.R → g.R → Prop) :
    (∀ x y, q x y) → j.AE q :=
  j.of_all

theorem scalarLE {a f b k} (hf : j.Stat a f) (hk : j.Stat b k) (h : a ≤ b) :
    j.AE (fun x y => k x y ≤ f x y) → j.AE (fun x y => f x y = k x y) :=
  fun gt => j.ae_mono (j.strict hk hf gt h) (fun _ _ => Eq.symm)

theorem scalarEq {a f b k} (hf : j.Stat a f) (hk : j.Stat b k) (h : a = b) :
    j.AE (fun x y => k x y ≤ f x y) → j.AE (fun x y => f x y = k x y) :=
  j.scalarLE hf hk h.le

end Arena.Joint

meta section
open Lean Meta Elab Arena
namespace Arena.Flat

structure Ctx where
  X : Expr
  Y : Expr
  ty : Expr
  j : Expr
  aptArgs : Array Expr
  jointArgs : Array Expr
  mass : Option Expr

/-- Make a context; store both argument spines. -/
def mkCtx (X Y : Expr) (mass : Option Expr) : MetaM Ctx := do
  let ty ← inferType X
  let j ← mkAppM ``Pt.joint #[X,Y]
  let apt ← inferType j
  unless apt.isAppOfArity ``Pt.Apt 5 do throwError "expected Apt"
  let some jt ← delta? apt | throwError "expected Apt"
  unless jt.isAppOf ``Joint do throwError "expected Apt"
  return { X,Y,ty,j,mass, aptArgs := apt.getAppArgs.push j, jointArgs := jt.getAppArgs.push j }

variable (c : Ctx)

/-- Apply a Joint.* lemma. No TC synthesis for projector parameters. -/
def Ctx.use (name : Name) (xs : Array Expr := #[]) : MetaM Expr := do
  let args := if ((← getEnv).getProjectionFnInfo? name).isSome then c.jointArgs else c.aptArgs
  let f ← mkAppOptM name (args.map some)
  if xs.isEmpty then return f
  mkAppM' f xs

private def literalZero (e : Expr) : Bool :=
  if e.isAppOfArity ``OfNat.ofNat 3 then (e.getArg! 1).rawNatLit? == some 0
  else e.isAppOfArity ``Zero.zero 2

private def shape (e : Expr) : Name := e.getAppFn.constName?.getD .anonymous

private def same (x y : Expr) := withReducibleAndInstances <|
  withNewMCtxDepth <| isDefEq x y

private abbrev Try := OptionT MetaM

variable {α : Type}

private def last (e : Expr) : Try Expr :=
  if let .app _ x := e then pure x else failure

private def last2 (e : Expr) : Try (Expr × Expr) :=
  if let .app (.app _ x) y := e then pure (x,y) else failure

private def last3 (e : Expr) : Try (Expr × Expr × Expr) :=
  if let .app (.app (.app _ x) y) z := e then pure (x,y,z) else failure

private def cleanHead (e : Expr) := e.consumeMData.headBeta

private def deeper (x : Unit → Try α) : Try α :=
  (withIncRecDepth (do checkSystem "flat"; return ← OptionT.run (x ())) : MetaM (Option α))

private partial def rep (e : Expr) : Try Expr := deeper fun _ => do
  let e := cleanHead e
  let n := shape e
  if literalZero e then return ← c.use ``Joint.rep_zero
  if n == ``Obj.const then return ← c.use ``Joint.rep_const #[← last e]
  if ← same e c.X then return ← c.use ``Joint.rep_X
  if ← same e c.Y then return ← c.use ``Joint.rep_Y
  if n == ``Pt.seg then
    let (x,y,a) ← last3 e
    return ← c.use ``Joint.rep_seg #[a, ← rep x, ← rep y]
  if n == ``Pt.shift || n == ``Pt.clip then
    let (x,a) ← last2 e
    return ← c.use (if n == ``Pt.shift then ``Joint.rep_shift else ``Joint.rep_clip) #[a, ← rep x]
  if n == ``HSMul.hSMul || n == ``SMul.smul then
    let (a,x) ← last2 e
    return ← c.use ``Joint.rep_smul #[a, ← rep x]
  let bin := match n with
    | ``HAdd.hAdd | ``Add.add => some ``Joint.rep_add
    | ``Max.max => some ``Joint.rep_sup
    | ``Min.min => some ``Joint.rep_inf
    | _ => none
  if let some lem := bin then
    let (x,y) ← last2 e
    return ← c.use lem #[← rep x, ← rep y]
  if let .fvar id := e then
    if let some x := (← id.getDecl).value? then
      return ← rep x
  failure

private def leaf (sq : Bool) (e : Expr) : Try Expr := do
  let n := shape e
  let some (lem,arity) := (match sq,n with
    | false,``Pt.pair => some (``Joint.stat_pair,2)
    | false,``Pt.d₁ => some (``Joint.stat_d₁,2)
    | false,``Pt.tr => some (``Joint.stat_tr,1)
    | false,``Pt.owe => some (``Joint.stat_owe,3)
    | false,``Obj.mass => some (``Joint.stat_mass,0)
    | true,``Pt.d => some (``Joint.stat_d,2)
    | true,``Pt.norm => some (``Joint.stat_norm,1)
    | true,``Pt.tail => some (``Joint.stat_tail,3)
    | _,_ => none) | failure
  -- same arena object
  unless e.getAppNumArgs == 3 + arity do failure
  for i in [0:3] do
    unless ← same (e.getArg! i) c.aptArgs[i]! do failure
  match arity with
  | 0 => return ← c.use lem
  | 1 => return ← c.use lem #[← rep c (← last e)]
  | 2 =>
    let (x,y) ← last2 e
    return ← c.use lem #[← rep c x, ← rep c y]
  | _ =>
    let (x,y,a) ← last3 e
    return ← c.use lem #[a, ← rep c x, ← rep c y]

private def asStat (e : Expr) (s : Option Expr) : Try Expr := do
  if let some p := s then return p
  let some m := c.mass | failure
  return ← c.use ``Joint.stat_const #[m,e]

private def captureTry (x : Try α) : Try (Option α) :=
  liftM (m := MetaM) x.run

private partial def stat (e : Expr) : Try Expr := deeper fun _ => do
  let e := cleanHead e
  if literalZero e then return ← c.use ``Joint.stat_zero
  match shape e with
  | ``HPow.hPow | ``Pow.pow =>
    let (x,a) ← last2 e
    let a := cleanHead a
    unless a.rawNatLit? == some 2 ||
      (a.isAppOfArity ``OfNat.ofNat 3 && (a.getArg! 1).rawNatLit? == some 2) do failure
    leaf c true (cleanHead x)
  | ``Neg.neg => return ← c.use ``Joint.stat_neg #[← stat (← last e)]
  | ``HAdd.hAdd | ``Add.add | ``HSub.hSub | ``Sub.sub =>
    let (x,y) ← last2 e
    let sx ← captureTry (stat x)
    let sy ← captureTry (stat y)
    if sx.isNone && sy.isNone then failure
    let lem := if e.isAppOf ``HAdd.hAdd || e.isAppOf ``Add.add then
      ``Joint.stat_add else ``Joint.stat_sub
    return ← c.use lem #[← asStat c x sx, ← asStat c y sy]
  | ``HDiv.hDiv | ``Div.div =>
    let (x,y) ← last2 e
    return ← c.use ``Joint.stat_div #[y, ← stat x]
  | ``HMul.hMul | ``Mul.mul =>
    let (x,y) ← last2 e
    if let some sy ← captureTry (stat y) then return ← c.use ``Joint.stat_mul #[x,sy]
    return ← c.use ``Joint.stat_mul_right #[y, ← stat x]
  | _ => leaf c false e

private inductive Form where
  | point (iff : Expr)
  | scalar (eq : Bool) (sx sy : Expr)

private def mustRep (e : Expr) : MetaM Expr := do
  let some p ← (rep c e).run | throwError "not in joint apartment: {e}"
  return p

private def mustStat (e : Expr) : MetaM Expr := do
  let some p ← (asStat c e (← (stat c e).run)).run
    | throwError "not a statistic (need mass normalization?): {e}"
  return p

private def parseProp (t : Expr) : MetaM Form := do
  let t := cleanHead t
  if t.isAppOfArity ``Pt.box 5 then
    return .point (← c.use ``Joint.rep_box #[t.getArg! 4, ← mustRep c (t.getArg! 3)])
  let (ty,x,y,eq) ← match_expr t with
    | Eq ty x y => pure (ty,x,y,true)
    | LE.le ty _ x y => pure (ty,x,y,false)
    | GE.ge ty _ y x => pure (ty,x,y,false)
    | _ => throwError "expected box, ≤ or ="
  if ← same ty c.ty then
    return .point (← c.use (if eq then ``Joint.rep_eq else ``Joint.rep_le)
      #[← mustRep c x, ← mustRep c y])
  return .scalar eq (← mustStat c x) (← mustStat c y)

/-- `f` expects `j.AE q`; prepend premises and reduce to ∀ x y ... -/
private def reduce (f : Expr) (prem : Array Expr) (names : List Name) (tag : Name) :
    MetaM (Expr × MVarId) := do
  let dom (t : Expr) : MetaM Expr := do
    let .forallE _ d _ _ ← inferType t | throwError "expected implication"
    return d
  let pred (t : Expr) : MetaM Expr := do
    let d ← dom t
    unless d.isAppOf ``Joint.AE do throwError "expected AE: {d}"
    return d.appArg!
  let mut fs := #[]
  let mut q ← pred f
  for h in prem.reverse do
    let g ← c.use ``Joint.peel #[q,h]
    fs := fs.push g
    q ← pred g
  let g ← c.use ``Joint.last #[q]
  let m ← mkFreshExprSyntheticOpaqueMVar (← Core.betaReduce (← dom g)) tag
  let pr := fs.foldr mkApp (mkApp g m)
  let (_,goal) ← m.mvarId!.introN (2 + prem.size) names
  return (mkApp f pr,goal)

def run (X Y : Expr) (mass : Option Expr) (hints : Array Expr) (names : List Name)
    (goal : MVarId) : MetaM (List MVarId) :=
  goal.withContext do
    goal.checkNotAssigned `flat
    let c ← mkCtx X Y mass
    let tag ← goal.getTag
    let mut prem := #[]
    let mut goals := #[]
    for h in hints do
      match ← parseProp c (← inferType h) with
      | .point iff => prem := prem.push (← mkAppM ``Iff.mp #[iff,h])
      | .scalar eq sx sy =>
        let f ← c.use (if eq then ``Joint.scalarEq else ``Joint.scalarLE) #[sx,sy,h]
        let (p,g) ← reduce c f prem (names.take (2 + prem.size)) tag
        prem := prem.push p
        goals := goals.push g
    let f ← match ← parseProp c (← instantiateMVars (← goal.getType)) with
      | .point iff => mkAppM ``Iff.mpr #[iff]
      | .scalar eq sx sy =>
        c.use (if eq then ``Joint.stat_eq else ``Joint.stat_le) #[sx,sy]
    let (p,g) ← reduce c f prem names tag
    unless ← isDefEq (← inferType p) (← goal.getType) do
      throwError "joint reduction type mismatch"
    unless ← goal.checkedAssign p do throwError "joint reduction failed"
    return (goals.push g).toList

end Arena.Flat
open Elab.Tactic

/-- Joint apartment reduction. `flat X Y` reduces a goal in the pair X,Y of
Arena points to a goal on scalars x,y. Require goal a point comparison
(`=`, `≤`, box) or comparison (`=`, `≤`) of statistics. Statistics:

* pair, tr, d₁, owe
* d, norm, tail, **squared**
* mass
* Linear combinations (product prefers statistic on right), 0.
* Constants if `flat (mass := h) X Y` with h proof `V.mass = 1`.

Give point comparison hypotheses with `flat X Y using h₁, h₂, ...`.
Can also give *tight* statistic hypotheses: a subgoal will ask the
pointwise **opposite inequality**, using earlier hints. Afterward
can assume pointwise equality.

Syntactic. X,Y are atoms (compared with instances transparency); other
points must be built with Arena operations. Can omit Y, defaults X.
Name variables with `... with x y h₁ h₂ ...`. -/
scoped syntax (name := flatTactic)
  &"flat" (ppSpace atomic("(" &"mass" " := ") term ")")?
  ppSpace term:max (ppSpace colGt term:max)?
  (" using " term,+)?
  (" with" (ppSpace colGt ident)*)? : tactic

@[tactic flatTactic] def evalFlat : Tactic
  | `(tactic| flat $[(mass := $m)]? $x $[$y]? $[using $hs,*]? $[with $ns*]?) =>
    withMainContext do
      let x ← elabTermEnsuringType x none
      let y ← match y with
        | some y => elabTermEnsuringType y (← inferType x)
        | none => pure x
      let m ← m.mapM (elabTermEnsuringType · none)
      let hs ← match hs with
        | some hs => hs.getElems.mapM (elabTermEnsuringType · none)
        | none => pure #[]
      let names := ((ns.getD #[]).map (·.getId)).toList
      liftMetaTactic fun g => do
        Flat.run (← instantiateMVars x) (← instantiateMVars y)
          (← m.mapM instantiateMVars) (← hs.mapM instantiateMVars) names g
  | _ => throwUnsupportedSyntax

end
end OAI.NumberTheory.RankCircuits
