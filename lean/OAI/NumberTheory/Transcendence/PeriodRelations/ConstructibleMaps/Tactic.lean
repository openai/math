module

public import OAI.NumberTheory.Transcendence.PeriodRelations.ConstructibleMaps.Stability

/-! # Automation for the constructible logical relation

`ac_sync` proves goals `Stable expr` or `Sync L expr` by decomposing expr as a
lambda-calculus term and using **typeclass synthesis** of Stable on the constant
pieces. It does beta and zeta on the way, no unfolding of definitions (except
of course in unification). It can also use local Sync hypotheses. No backward
chaining search except the typeclass engine.

Register your operations using Stable instances on the **bare operation**, e.g.

```
instance : Stable (@List.length α) := ...
```

not

```
instance (l : List α) : Stable l → Stable l.length := ...
```

Indeed, to prove e.g. `Stable (fun x : List ℂ => x.length + 1)`, we want
the former fact.

Beyond ordinary nondependent lambda calculus, supports:

* ∀ (Full), implication;
* ite;
* subtype constructor;
* set comprehension (register stability of `Set.ofPred`).

No particular support for dependent functions, projections in kernel form,
terms with metavariables. Every type in the decomposition must have a Rel
instance. If stuck, try `unfold`/`change`/etc accordingly.
-/

namespace OAI.NumberTheory.Transcendence.PeriodRelations.ConstructibleMaps.Tactic

public theorem by_if {α : Type*} [Rel α] {L : Lens}
    {p : Option ℕ → Prop} {x y : Option ℕ → α}
    (hp : Sync L p) (hx : Sync L x) (hy : Sync L y) (d : DecidablePred p) :
    Sync L (fun i => @ite α (p i) (d i) (x i) (y i)) := by
  let := d
  exact sync_if hp hx hy

public theorem by_subtype {α : Type*} [Rel α] {L : Lens}
    {x : Option ℕ → α} (hx : Sync L x) (p : α → Prop)
    (h : ∀ i, p (x i)) :
    Sync L (fun i => Subtype.mk _ (h i)) := sync_subtype _ hx

public meta section

open Lean Meta Elab Tactic

inductive Action where
  | closed (pr : Expr)
  | lam
  | split (lemmaName : Name) (subs args : Array Expr)

private def itemType (g : MVarId) : MetaM Expr := do
  return (← instantiateMVars (← g.getType)).consumeMData

private def missing (body type : Expr) : MessageData :=
  m!"ac_sync: no stability/sync rule found up to{indentExpr body}\nof type{indentExpr type}"

private partial def head (e : Expr) : Expr :=
  let f := e.getAppFn
  match f with
  | .mdata _ f => head (mkAppN f e.getAppArgs)
  | .letE _ _ v b _ => head (mkAppN (b.instantiate1 v) e.getAppArgs)
  | _ => if e.isHeadBetaTarget then head e.headBeta else e

private def sequence (t e : Expr) : MetaM Expr := do
  let ty ← inferType e
  if ty.containsFVar t.fvarId! then
    throwError "ac_sync: dependent type{indentExpr ty}"
  mkLambdaFVars #[t] e

private def action (target L t body : Expr) : MetaM Action := do
  let e := head body
  if !(e.containsFVar t.fvarId!) then
    -- Reuse type and Rel instance of target. This also works for type synonyms.
    let args := target.getAppArgs
    let ty := mkApp3 (mkConst ``Stable target.getAppFn.constLevels!)
      args[0]! args[1]! e
    if let .some h ← trySynthInstance ty then
      if !(h.containsFVar t.fvarId!) then
        -- Stable.sync h L
        return .closed (mkApp5 (mkConst ``Stable.sync target.getAppFn.constLevels!)
          args[0]! args[1]! e h L)
  if e.isLambda then return .lam
  if let .forallE n d b bi := e then
    if ← isProp d then
      if b.hasLooseBVars then
        throwError "ac_sync: dependent implication{indentExpr e}"
      return .split ``sync_imp #[← sequence t d, ← sequence t b] #[]
    return .split ``sync_forall #[← sequence t (.lam n d b bi)] #[]
  if e.isAppOfArity ``ite 5 then
    let a := e.getAppArgs
    return .split ``by_if (← #[a[1]!, a[3]!, a[4]!].mapM (sequence t))
      #[← mkLambdaFVars #[t] a[2]!]
  if e.isAppOfArity ``Subtype.mk 4 then
    let a := e.getAppArgs
    if a[1]!.containsFVar t.fvarId! then
      throwError "ac_sync: dependent subtype{indentExpr e}"
    return .split ``by_subtype #[← sequence t a[2]!] #[a[1]!, ← mkLambdaFVars #[t] a[3]!]

  if e.isAppOfArity ``OfNat.ofNat 3 then
    let a := e.getAppArgs
    let cast ← mkAppOptM ``Nat.cast #[a[0]!, none]
    return .split ``Sync.ap #[← sequence t cast, ← sequence t a[1]!] #[]
  if let .app f a := e then
    if a != t then
      let ft ← whnfD (← inferType f)
      if ft.isArrow then
        return .split ``Sync.ap #[← sequence t f, ← sequence t a] #[]
  throwError (missing e (← inferType e))

private def closeGoal (g : MVarId) (target proof : Expr) : MetaM Unit := do
  let ty ← inferType proof
  unless ← isDefEq target ty do
    throwError "ac_sync: expected{indentExpr target}\ngot{indentExpr ty}"
  g.assign proof

def step (g : MVarId) : MetaM (List MVarId) := g.withContext do
  let target ← itemType g
  if target.isAppOfArity ``Stable 3 then
    let [g'] ← g.constructor
      | throwError "ac_sync: could not reduce Stable"
    return [(← g'.intro1P).2]
  unless target.isAppOfArity ``Sync 4 do
    throwError "ac_sync: expected Stable or Sync"
  -- Use local Sync hypotheses.
  for d in (← getLCtx) do
    if !d.isImplementationDetail && (← instantiateMVars d.type).consumeMData.headBeta.consumeMData.isAppOf ``Sync then
      if ← withReducibleAndInstances <| isDefEq target d.type then
        g.assign d.toExpr
        return []
  let x := target.appArg!
  let L := target.appFn!.appArg!
  let tTy := mkApp (mkConst ``Option [.zero]) (mkConst ``Nat)
  let act ← withLocalDeclD `t tTy fun t => action target L t (.app x t)
  match act with
  | .closed pr =>
    closeGoal g target pr
    return []
  | .lam =>
    return [(← g.introN 2).2]

  | .split name subs args =>
    let gs ← subs.mapM fun y => do
      let subTarget ← try
          mkAppM ``Sync #[L, y]
        catch e =>
          throwError "ac_sync: stuck at{indentExpr x}\n{e.toMessageData}"
      mkFreshExprSyntheticOpaqueMVar subTarget
    closeGoal g target (← mkAppM name (gs ++ args))
    return gs.toList.map Expr.mvarId!

partial def solve (g : MVarId) : MetaM Unit := withIncRecDepth do
  for x in ← step g do solve x

/-- Prove Stable or Sync by lambda decomposition and Stable instances. -/
elab &"ac_sync" : tactic => liftMetaTactic fun g => do
  solve g
  return []

/-- Single step of ac_sync. -/
elab &"ac_sync_step" : tactic => liftMetaTactic step

end

end OAI.NumberTheory.Transcendence.PeriodRelations.ConstructibleMaps.Tactic

namespace OAI.NumberTheory.Transcendence.PeriodRelations.ConstructibleMaps

example : Stable (fun (p : ℂ → Prop) x => ∃ y : ℂ, (p x ↔ p y) ∧ ∀ z, z = y → p z) := by
  ac_sync

open Classical in
example : Stable (fun (p : ℂ → Prop) x =>
    (⟨if p x then x else x, trivial⟩ : { _z : ℂ // True })) := by
  ac_sync

example (L : Lens) (f : Option ℕ → ℂ → Prop) (hf : Sync L f) :
    Sync L (fun t x => f t x ↔ ∀ y, x = y → f t y) := by
  ac_sync

end OAI.NumberTheory.Transcendence.PeriodRelations.ConstructibleMaps
