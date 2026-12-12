module

public import OAI.NumberTheory.Transcendence.Geo.SA.EffMapDefs
public import OAI.NumberTheory.Transcendence.Eff.DataOps

/-! # Effective semialgebraic closure, basics

The node `ESABase` states basic operations on effective semialgebraic
descriptions. We derive closure under e.g. all propositional operations,
some real arithmetic, and constructions using subtypes.

Most of these operations are registered for the `esa_eff` tactic.

`esa` is the task of effectively describing a semialgebraic map,
via Boolean formulas in integer polynomial signs, query by query.
See `EffDefs`, and `EffMapDefs` for binder macros. In
`OAI.NumberTheory.Transcendence.Effective`.
For general effective tactics `eff`, `eff_intro`, `eff_obtain`, etc.,
see `OAI.NumberTheory.Transcendence.Eff.Tactic`.

* Use `esa_eff` for building algorithms including esa descriptions.
* Use `esa_via g` on goal `esa f` to reduce to `esa g` and `g = f`.
  Also works for other tasks, replacing the **last argument**.
* To decide a sentence (`getE p`): `eff_apply esa.decide`, then
  need `esaC p` (`esa` for constant), often by `esa_eff`.
* To describe a map via graph: `eff_apply esa.of_graph`, then need
  `saQuant` (effective projection property) for output type and
  `esa` of graph relation.
* `saEq` similarly is the task for comparison by equality.
* `eff_unbox` unfolds tasks like `esa` past an eta-expansion
  wrapper. Also `eff_unbox at h`.
* Examples throughout.
* More operations (general algebraic structures,
  finite-dimensional spaces/presentations, ...) in later modules.
-/

/-!
# Automation for effective semialgebraicity

`esa_eff` extends `eff` (same options) with a few search rules.

* For tasks `esa (fun x => ...)` it can match rules, including local
  hypotheses, **up to precomposition**.
* Uses this with rules under the same head symbol. E.g. from `esa f`
  one can handle `esa (fun x => f (g x))` provided one can handle
  `esa g`. Or `esa (fun p => f p.1 p.2)` and
  `esa (fun x => f (g x) (h x))`, by proving the goal for the pair.
  Or `esaC c` and `esa (fun _ => c)`.
* For global lemmas skips precomposition if the domain type is a bare
  variable. It's easiest to write compositional lemmas for those cases.
* Also tries taking off a constant trailing argument (indexing with
  an effective index); and lambda (the other direction, to make a
  function-valued esa by an algorithm given an index).
* Can use the `(unfoldVal := d)` option to allow unfolding in the
  body head position as well, as fallback.
* Uses `[ESACombinators]` (typically via a superclass projection).

Limitations include the same syntactic and uniformity considerations
as `eff`. Solving assumes typical goals with no holes. Use traces
`Eff`, `EffMatch`. For best indexing, try writing related goals
and hypotheses similarly - e.g., if working with membership in a set,
write `esa (fun x => x ∈ S)` rather than `esa S`.
-/

public section

namespace OAI.NumberTheory.Transcendence.Effective

/-- Basic combinators for the esa search tactic. -/
class ESACombinators : Prop where
  comp : Can (ECODE X Y Z, ALL (f : Y → Z) (g : X → Y),
    esa f ⟶ₑ esa g ⟶ₑ esa (fun x => f (g x)))
  app : Can (ECODE X,
    ALL (ι : Type) [ERep ι] (Y : ι → Type) [∀ i, SACode (Y i)]
      (f : X → ∀ i, Y i) (i : ι),
      esa f ⟶ₑ getE i ⟶ₑ esa (fun x => f x i))
  pi : Can (ECODE X,
    ALL (ι : Type) [ERep ι] (Y : ι → Type) [∀ i, SACode (Y i)]
      (f : X → ∀ i, Y i),
      (INPUT i, esa (fun x => f x i)) ⟶ₑ esa f)

namespace Tactic.ESASearch
meta section

open Lean Meta Search
open Geo.SA

structure Shape extends Tac.Fn where
  instX : Expr
  instY : Expr
  deriving Inhabited

def shape? (e : Expr) : Option Shape := do
  guard <| e.isAppOf ``esa
  let #[x, y, ix, iy, f] := e.getAppArgs | none
  some ⟨Tac.mkFn x y f, ix, iy⟩

def Shape.task (s : Shape) : Expr :=
  mkApp5 (mkConst ``esa) s.dom s.cod s.instX s.instY s.lam

def root : DiscrTree.Key := .const ``esa 5

structure Partial where
  task : Expr
  ev : Evidence

/-- Instantiate a combinator. -/
def combinator? (name : Name) (params : Array Expr) : SearchM (Option Partial) := do
  let .some inst ← trySynthInstance (mkConst ``ESACombinators) | return none
  let h := mkApp (mkConst name) inst
  let some (.can task) := claim? (← inferType h) | throwError "expected combinator"
  let some ev ← Search.uniform? (.ofCan (← here) task h) | return none
  let mut p := { task, ev }
  for x in params do
    let .all scope _ ← form p.task | throwError "expected quantifier"
    p := ⟨scope.atArg x, p.ev.spec x⟩
  return some p

def Partial.apply (p : Partial) (arg : Evidence) : SearchM Partial := do
  let .arrow a b ← form p.task | throwError "expected arrow"
  return ⟨b, p.ev.apply (← here) a b arg⟩

def finish (solve : Solve) (p : Partial) (n : Nat) : SearchM Result := do
  let mut q := p
  for _ in [:n] do
    let .arrow a _ ← form q.task | throwError "expected arrow"
    let some ev ← solve a | return none
    q ← q.apply ev
  return some q.ev

/-! ### Lambda and app -/

structure Family where
  idx : Expr
  rep : Expr
  fam : Expr
  inst : Expr

def Family.instPi (f : Family) : Expr :=
  mkApp4 (mkConst ``SACode.instForallOfERep) f.idx f.rep f.fam f.inst

def family? (ty : Expr) : MetaM (Option Family) := withDefault do
  let .forallE n i b _ ← whnf ty | return none
  unless ← isLevelDefEq (← getLevel i) 1 do return none
  let .some rep ← trySynthInstance (mkApp (mkConst ``ERep [1]) i) | return none
  withLocalDeclD n i fun x => do
    let y := b.instantiate1 x
    unless ← isLevelDefEq (← getLevel y) 1 do return none
    let .some inst ← trySynthInstance (mkApp (mkConst ``SACode) y) | return none
    return some ⟨i, rep, ← mkLambdaFVars #[x] y, ← mkLambdaFVars #[x] inst⟩

def lambda? (solve : Solve) (s : Shape) : SearchM Result := do
  unless s.body.isLambda do return none
  let some f ← family? s.cod | return none
  unless ← withDefault (isDefEq f.instPi s.instY) do return none
  trace[Eff] "esa lambda"
  let some p ← combinator? ``ESACombinators.pi
    #[s.dom, s.instX, f.idx, f.rep, f.fam, f.inst, s.lam] | return none
  finish solve p 1

def peel? (solve : Solve) (s : Shape) : SearchM Result := do
  let some (g, i) ← s.toFn.peel? | return none
  let some f ← family? g.cod | return none
  unless ← withDefault (isDefEq (mkApp f.inst i) s.instY) do return none
  trace[Eff] "esa peel"
  let some p ← combinator? ``ESACombinators.app
    #[s.dom, s.instX, f.idx, f.rep, f.fam, f.inst, g.lam, i] | return none
  -- Keep the raw type (may be an alias such as Matrix) for search.
  let .some inst ← trySynthInstance (mkApp (mkConst ``SACode) g.cod) | return none
  unless ← withDefault (isDefEq inst f.instPi) do return none
  let some ev ← solve (Shape.task ⟨g, s.instX, inst⟩) | return none
  finish solve (← p.apply ev) 1

/-! ### Precomposition matching

Try to match the rule against the target function after plugging
a metavariable (function) or tuple of such for the precomposition.
Choose tuple grouping according to projection paths in the rule.
-/

abbrev ProjPath := List Nat

private def prodProj? (e : Expr) : Option (Nat × Expr) :=
  if let .proj ``Prod i p := e.getAppFn then some (i,p)
  else if e.isAppOf ``Prod.fst then e.getAppArgs[2]?.map (0, ·)
  else if e.isAppOf ``Prod.snd then e.getAppArgs[2]?.map (1, ·)
  else none

private partial def projPath? (x e : Expr) : Option ProjPath := do
  let e := e.consumeMData
  if e == x then return []
  let (i,p) ← prodProj? e
  return i :: (← projPath? x p)

def splits (r : Shape) : MetaM (Std.HashSet ProjPath) := do
  let b ← Tac.shrink r.body
  withLocalDeclD `x r.dom fun x => do
    let go : StateRefT (Std.HashSet ProjPath) MetaM Unit :=
      (b.instantiate1 x).forEach fun e => do
        if let some (_,p) := prodProj? e then
          if let some path := projPath? x p then
            modify (·.insert path)
    return (← go.run {}).2

partial def tuple (s : Std.HashSet ProjPath) (x y : Expr)
    (path : ProjPath := []) : MetaM Expr := withIncRecDepth do
  let t ← whnf y
  if let .const ``PUnit us := t then
    return mkConst ``PUnit.unit us
  if s.contains path && t.isAppOfArity ``Prod 2 then
    let l := t.getArg! 0
    let r := t.getArg! 1
    return mkApp4 (mkConst ``Prod.mk t.getAppFn.constLevels!) l r
      (← tuple s x l (0::path)) (← tuple s x r (1::path))
  return mkApp (← mkFreshExprMVar (← mkArrow x y)) (.bvar 0)

/-- Fill as in the rule matcher in Eff.Rules (TC synthesis or discharger). -/
def fill (cfg : MatchConfig) (args : Array Expr) (minIndex : Nat) : MetaM Bool := do
  let mut todo ← pending
  for _ in [:4] do
    if todo.isEmpty then break
    let mut progress := false
    for m in todo do
      if ← fillOne m then progress := true
    todo ← pending
    unless progress do break
  if let some m := todo[0]? then
    m.withContext do
      trace[EffMatch] "unresolved parameter: {mkMVar m} : {← m.getType}"
    return false
  return true
where
  pending := do
    let (_, st) ← (args.forM (fun e => Meta.collectMVars e)).run {}
    st.result.filterM fun m => do
      return (← m.getDecl).index >= minIndex && !(← m.isDelayedAssigned)
  fillOne m := do
    if ← fillTC m then return true
    unless ← isOpenParam m do return false
    m.withContext do
      let p ← instantiateMVars (← m.getType)
      if ← isProp p then
        if let some h ← cfg.discharge p then return ← isDefEq (mkMVar m) h
      return false

/-- Specialized rule plan and the precomposition. -/
def matchComp? (cfg : MatchConfig) (t : Shape) (rule : Rule) :
    MetaM (Option (Plan × Expr)) := withTransparency cfg.transparency do
  unless ← rule.enabled do return none
  trace[EffMatch] "trying composition: {rule.label} on {t.task}"
  let before ← saveState
  let minIndex := (← getMCtx).mvarCounter
  let s ← rule.fresh
  let some r := shape? (s.apply rule rule.plan.result) | return none
  let checkpoint ← saveState
  let attempt (split : Std.HashSet ProjPath) : MetaM (Option (Plan × Expr)) := do
    let arg ← tuple split t.dom r.dom
    let pat : Shape := { r with
      dom := t.dom
      instX := t.instX
      body := ← Tac.shrink (r.body.instantiate1 arg) }
    seedMatch (s.args.map (·.mvarId!)) pat.task t.task
    unless (← agrees r.cod t.cod) && (← agrees r.instY t.instY) &&
        (← agrees pat.lam t.lam) do
      trace[EffMatch] "composition mismatch: {pat.task}"
      return none
    let pre := mkLambda `x .default t.dom arg
    unless ← fill cfg (s.args.push pre) minIndex do return none
    let s : RuleSubst := ⟨← s.levels.mapM instantiateLevelMVars, ← s.args.mapM instantiateMVars⟩
    return some (rule.plan.mapExpr (s.apply rule), ← instantiateMVars pre)
  if let some p ← attempt {} then return some p
  checkpoint.restore
  let paths ← splits r
  unless paths.isEmpty do
    if let some p ← attempt paths then return some p
  before.restore
  return none
where
  agrees p z := do isDefEq (← instantiateMVars p) z

def comp? (solve : Solve) (t : Shape) (rule : Rule) : SearchM Result := do
  let cfg := (← read).config
  if let .attributeRule name _ := rule.origin then
    if cfg.skip.contains name then return none
    -- Prefer spelling those rules in compositional form
    unless rule.plan.result.isAppOfArity ``esa 5 do return none
    if (rule.plan.result.getArg! 0).consumeMData.isBVar then return none
  let some (plan, pre) ← matchComp? cfg.toMatchConfig t rule | return none
  trace[Eff] "esa precompose: {rule.label} with {pre}"
  let some r := shape? plan.result | return none
  let some p ← combinator? ``ESACombinators.comp
    #[t.dom, t.instX, r.dom, r.instX, r.cod, r.instY, r.lam, pre] | return none
  let some ev ← viaPlan solve plan | return none
  finish solve (← p.apply ev) 1

/-- Retrieve candidate rules by the function head key. For an esa task,
keys are (esa; domain; codomain; function; ...), since the two type heads
just have one key each. -/
def compRules (tree : RuleTree) (path : Path) : Array Rule := Id.run do
  let some cod := path.keys[2]? | return #[]
  let some hd := path.keys[3]? | return #[]
  let some (.node _ doms) := tree.root.find? root | return #[]
  let mut out := #[]
  for (_, .node _ cods) in doms do
    for (k, .node _ children) in cods do
      unless k == cod || k == .star do continue
      if let some (_, trie) := children.binSearch (hd, default) (fun a b => a.1 < b.1) then
        out ← trie.foldValuesM (fun rs r => return rs.push r) out
  return out.reverse

/-! ### Solver -/

def expand? (cfg : Search.Config) (s : Shape) : MetaM (Option Shape) :=
  withLocalDeclD `x s.dom fun x => withReducible do
    let e := s.body.instantiate1 x
    let mut e' ← whnfCore e
    if e' == e then
      let user := e.getAppFn.constName?.any (cfg.unfoldValues.contains ·)
      if let some z ← (if user then withDefault (unfoldDefinition? e) else unfoldDefinition? e) then
        e' ← whnfCore z
    if e' == e then return none
    let b ← Tac.normBody s.dom (e'.abstract #[x])
    return if b == s.body then none else some { s with body := b }

/-- Hook. The global esa rules are passed separately, so we can use a
custom order. Thus when we get control on an esa task, direct matching of
local rules has already been tried. -/
def hook (globalEsa : RuleTree) : Hook := fun solve target => do
  let some s := shape? target | return none
  let b ← Tac.normBody s.dom s.body
  if b != s.body then
    return ← solve { s with body := b }.task
  let path ← Index.encode { locals := ← getLCtx, pattern := false } target
  for rule in (compRules (← read).localRules path).mergeSort Rule.before do
    if let some ev ← comp? solve s rule then return some ev
  let direct := Index.lookup globalEsa path
  let comp := compRules globalEsa path
  let all := (direct.map (false, ·) ++ comp.map (true, ·)).mergeSort
    fun a b => Rule.before a.2 b.2
  for (pre, rule) in all do
    if pre then
      if let some ev ← comp? solve s rule then return some ev
    else
      if let some ev ← viaRule solve rule target then return some ev
  if let some ev ← lambda? solve s then return some ev
  if let some ev ← peel? solve s then return some ev
  if let some u ← expand? (← read).config s then solve u.task
  else return none

def partition (rules : RuleTree) : RuleTree × RuleTree :=
  if let some trie := rules.root.find? root then
    let s : RuleTree := {}
    ({ root := rules.root.erase root }, { root := s.root.insert root trie })
  else (rules, {})

/-- Like `eff` with extra rules for effective semialgebraicity. -/
elab &"esa_eff" opts:effOpts : tactic =>
  holeTactic fun hole => do
    let (cfg, rules) ← parseEffOpts opts
    let (other, sa) := partition rules
    solveHole hole cfg other (hook sa)
    return []

end
end Tactic.ESASearch

namespace Tactic.ESASearch

theorem viaArg (s : EEnv) (e : EProg) (α : Sort*) (t : α → ETask) (x y : α)
    (h : Runs s e (t y)) (eq : y = x) : Runs s e (t x) :=
  eq ▸ h

open Lean Meta

/-- On `esa x` (or generally `t x`), `esa_via y` gives tasks `esa y`
(resp. `t y`) and `y = x`. -/
elab &"esa_via " t:term : tactic => holeTactic fun hole => do
  let .app f x ← normalize hole.task | throwError "expected application"
  let .forallE _ α cod _ ← whnfD (← inferType f) | throwError "expected function"
  if cod.hasLooseBVars then throwError "expected nondependent application"
  let u ← getLevel α
  let (y, gs) ← elabWithHoles t α
  let g ← mkHole hole.env hole.slot (mkApp f y) (← hole.goal.getTag)
  let h ← hole.newProof (← mkEq y x)
  setProof hole.goal <| mkApp8 (mkConst ``viaArg [u]) hole.env (mkMVar hole.slot)
    α f x y (mkMVar g.goal) h
  return gs ++ [g.goal, h.mvarId!]

end Tactic.ESASearch

end OAI.NumberTheory.Transcendence.Effective
end

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective
open Geo SACode

/-! ## Operations independent of QE

Most of these are definitional conversions, or just query dispatch.
-/

namespace esa

theorem unfold :
    Can (ECODE X Y, SAINPUT f : X → Y, esaImpl f) := by
  eff_intro X _ Y _ f _
  eff_change esa f
  eff

theorem mk :
    Can (ECODE X Y, ALL f : X → Y, esaImpl f ⟶ₑ esa f) := by
  eff_intro X _ Y _ f _
  eff_change esaImpl f
  eff

@[effect] theorem unit :
    Can (ECODE X, esa (fun _ : X => ())) := by
  eff_intro X _
  eff_apply mk
  eff_intro q
  eff_abort
  exact nomatch (q : Empty)

@[effect] theorem pair :
    Can (ECODE X Y Z, SAINPUT f : X → Y, SAINPUT g : X → Z,
      esa (fun x => (f x, g x))) := by
  eff_intro X _ Y _ Z _ f hf g hg
  eff_change esaImpl f at hf
  eff_change esaImpl g at hg
  eff_apply mk
  eff_intro q
  eff_destruct! q with [q] [q]
  · eff_apply hf q
    eff
  · eff_apply hg q
    eff

@[effect] theorem fst :
    Can (ECODE X Y Z, SAINPUT f : X → Y × Z,
      esa (fun x => (f x).1)) := by
  eff_intro X _ Y _ Z _ f hf
  eff_change esaImpl f at hf
  eff_apply mk
  eff_intro q
  eff_apply hf (.inl q)
  eff

@[effect] theorem snd :
    Can (ECODE X Y Z, SAINPUT f : X → Y × Z,
      esa (fun x => (f x).2)) := by
  eff_intro X _ Y _ Z _ f hf
  eff_change esaImpl f at hf
  eff_apply mk
  eff_intro q
  eff_apply hf (.inr q)
  eff

@[effect] theorem val :
    Can (ECODE X Y, ALL p : Y → Prop, SAINPUT f : X → Subtype p,
      esa (fun x => (f x).val)) := by
  eff_intro X _ Y _ p f _
  eff_change esa f
  eff

@[effect] theorem subtype_mk :
    Can (ECODE X Y, ALL p : Y → Prop, SAINPUT f : X → Y,
      ALL h : ∀ x, p (f x), esa (fun x => (⟨f x, h x⟩ : Subtype p))) := by
  eff_intro X _ Y _ p f _ h
  eff_change esa f
  eff

@[effect] theorem complex_mk :
    Can (ECODE X, SAINPUT f g : X → ℝ, esa (fun x => Complex.mk (f x) (g x))) := by
  eff_intro X _ f _ g _
  eff_change esa (fun x => (f x, g x))
  eff

@[effect] theorem re :
    Can (ECODE X, SAINPUT f : X → ℂ, esa (fun x => (f x).re)) := by
  eff_intro X _ f _
  eff_apply fst X ℝ ℝ (fun x => ((f x).re, (f x).im))
  eff_change esa f
  eff

@[effect] theorem im :
    Can (ECODE X, SAINPUT f : X → ℂ, esa (fun x => (f x).im)) := by
  eff_intro X _ f _
  eff_apply snd X ℝ ℝ (fun x => ((f x).re, (f x).im))
  eff_change esa f
  eff

theorem of_eval :
    Can (ECODE X Y, ALL f : X → Y,
      (INPUT q, esa (fun x => eval (f x) q)) ⟶ₑ esa f) := by
  eff_intro X _ Y _ f h
  eff_apply mk
  eff_intro q
  eff_have k := h q
  · eff
  eff_change esaImpl (fun x => eval (f x) q) at k
  eff_apply k ()
  eff

@[effect] theorem query :
    Can (ECODE X Y, SAINPUT f : X → Y, INPUT q, esa (fun x => eval (f x) q)) := by
  eff_intro X _ Y _ f h q
  eff_apply mk
  eff_intro _
  eff_change esaImpl f at h
  eff_apply h q
  eff

theorem app : Can (ECODE X,
    ALL (ι : Type) [ERep ι] (Y : ι → Type) [∀ i, SACode (Y i)]
      (f : X → ∀ i, Y i) (i : ι),
      esa f ⟶ₑ getE i ⟶ₑ esa (fun x => f x i)) := by
  eff_intro X _ ι _ Y _ f i _ _
  eff_apply of_eval
  eff_intro q
  eff_change esa (fun x => eval (f x) (⟨i,q⟩ : vars (∀ i, Y i)))
  eff

theorem pi : Can (ECODE X,
    ALL (ι : Type) [ERep ι] (Y : ι → Type) [∀ i, SACode (Y i)]
      (f : X → ∀ i, Y i),
      (INPUT i, esa (fun x => f x i)) ⟶ₑ esa f) := by
  eff_intro X _ ι _ Y _ f _
  eff_apply of_eval
  eff_intro q
  eff_change esa (fun x => eval (f x q.1) q.2)
  eff

@[effect] theorem getMap :
    Can (ECODE X Y, ALL [SACoord X] [SACoord Y],
      SAINPUT f : X → Y, ALL h : SA ∅ f, getE (SAMap.mk f h)) := by
  eff_intro X _ Y _ _ _ f _ h
  eff_change esa f
  eff

theorem ofMap :
    Can (ECODE X Y, ALL [SACoord X] [SACoord Y],
      INPUT f : SAMap X Y, esa f) := by
  eff_intro X _ Y _ _ _ f
  eff_change getE f
  eff

@[effect] theorem getPoint :
    Can (ECODE X, ALL [SACoord X] (x : X) (h : SA.Const ∅ x),
      esaC x ⟶ₑ getE (SAPoint.mk x h)) := by
  eff_intro X _ _ x h _
  eff_change esaC x
  eff

@[effect] theorem ofPoint :
    Can (ECODE X, ALL [SACoord X], INPUT x : SAPoint X, esaC x.val) := by
  eff_intro X _ _ x
  eff_change getE x
  eff

end esa

/-! ## Node -/

/-- Primitive closure operations. -/
class ESABase : Prop extends ESACombinators where
  self : Can (ECODE X, esa (fun x : X => x))
  of_raw : Can (ECODE X, ALL p : X → Prop, eraw p ⟶ₑ esa p)
  raw : Can (ECODE X, SAINPUT p : X → Prop, eraw p)
  top : Can (esaC True)
  conj : Can (ECODE X, SAINPUT p q : X → Prop, esa (fun x => p x ∧ q x))
  neg : Can (ECODE X, SAINPUT p : X → Prop, esa (fun x => ¬ p x))
  real_exists : Can (ECODE X, ALL p : X → ℝ → Prop,
    esa (fun z : X × ℝ => p z.1 z.2) ⟶ₑ esa (fun x => ∃ y, p x y))
  decide : Can (ALL p : Prop, esaC p ⟶ₑ getE p)
  zero : Can (esaC (0 : ℝ))
  one : Can (esaC (1 : ℝ))
  add : Can (esa (fun p : ℝ × ℝ => p.1 + p.2))
  mul : Can (esa (fun p : ℝ × ℝ => p.1 * p.2))
  lt : Can (esa (fun p : ℝ × ℝ => p.1 < p.2))

namespace ESABase
attribute [effect] self top conj neg real_exists zero one add mul lt
end ESABase

namespace esa
variable [ESABase]

/-! ## Functions -/

@[effect] theorem comp :
    Can (ECODE X Y Z, SAINPUT f : Y → Z, SAINPUT g : X → Y, esa (f ∘ g)) := by
  eff_intro X _ Y _ Z _ f _ g _
  eff_change esa (fun x => f (g x))
  esa_eff

omit [ESABase] in
@[effect] theorem id_fn :
    Can (ECODE X Y, SAINPUT f : X → Y, esa (fun x => id (f x))) := by
  eff_intro X _ Y _ f _
  eff_change esa f
  eff

@[effect] theorem map_app :
    Can (ECODE X Y Z, ALL [SACoord Y] [SACoord Z], INPUT f : SAMap Y Z,
      SAINPUT g : X → Y, esa (fun x => f (g x))) := by
  eff_intro X _ Y _ Z _ _ _ f g _
  eff_have := ofMap Y Z f
  · eff
  esa_eff

/-- By definition of the representation this is equivalent to `esa f`. -/
theorem real_graph :
    Can (ECODE X, ALL f : X → ℝ, esa (fun z : X × ℝ => f z.1 = z.2) ⟶ₑ esa f) := by
  eff_intro X _ f _
  eff_apply mk
  eff_intro _
  eff_change eraw (fun z : X × ℝ => f z.1 = z.2)
  eff_apply ESABase.raw
  eff

/-! ## Logic -/

@[effect] theorem disj :
    Can (ECODE X, SAINPUT p q : X → Prop, esa (fun x => p x ∨ q x)) := by
  eff_intro X _ p _ q _
  esa_via fun x => ¬ (¬ p x ∧ ¬ q x)
  · esa_eff
  · ext; tauto

@[effect] theorem imp :
    Can (ECODE X, SAINPUT p q : X → Prop, esa (fun x => p x → q x)) := by
  eff_intro X _ p _ q _
  esa_via fun x => ¬ p x ∨ q x
  · esa_eff
  · ext; tauto

@[effect] theorem iff :
    Can (ECODE X, SAINPUT p q : X → Prop, esa (fun x => p x ↔ q x)) := by
  eff_intro X _ p _ q _
  esa_via fun x => (p x → q x) ∧ (q x → p x)
  · esa_eff
  · ext; tauto

@[effect] theorem bot : Can (esaC False) := by
  esa_via (¬ True)
  · esa_eff
  · simp

@[effect 700] theorem of_decide :
    Can (ECODE X, INPUT p : Prop, esa (fun _ : X => p)) := by
  eff_intro X _ p
  eff_cases h : p
  · eff
  · rw [eq_true h]
    esa_eff
  · rw [eq_false h]
    esa_eff

theorem extend_pred :
    Can (ECODE X, ALL p : X → Prop, SAINPUT q : Subtype p → Prop,
      SOME r : X → Prop, ensureE (∀ z : Subtype p, r z.val ↔ q z) (esa r)) := by
  eff_intro X _ p q _
  eff_obtain g hg := ESABase.raw (Subtype p) q
  · eff
  eff_use fun x => g.eval (@eval X _ x)
  eff_split
  · eff_apply ESABase.of_raw
    eff_use g
    · eff
    · exact fun _ => Iff.rfl
  · exact hg

@[effect] theorem exists_proof :
    Can (ECODE X, SAINPUT p : X → Prop, ALL q : ∀ x, p x → Prop,
      esa (fun z : Subtype p => q z.val z.property) ⟶ₑ esa (fun x => ∃ h, q x h)) := by
  eff_intro X _ p _ q _
  eff_obtain r hr := extend_pred X p (fun z => q z.val z.property)
  · eff
  esa_via fun x => p x ∧ r x
  · esa_eff
  · ext x
    exact ⟨fun ⟨h,hrx⟩ => ⟨h,(hr ⟨x,h⟩).mp hrx⟩,
      fun ⟨h,hq⟩ => ⟨h,(hr ⟨x,h⟩).mpr hq⟩⟩

@[effect 970] theorem forall_proof :
    Can (ECODE X, SAINPUT p : X → Prop, ALL q : ∀ x, p x → Prop,
      esa (fun z : Subtype p => q z.val z.property) ⟶ₑ esa (fun x => ∀ h, q x h)) := by
  eff_intro X _ p _ q _
  esa_via fun x => ¬ ∃ h, ¬ q x h
  · esa_eff
  · simp

@[effect] theorem forall_real :
    Can (ECODE X, ALL q : X → ℝ → Prop,
      esa (fun z : X × ℝ => q z.1 z.2) ⟶ₑ esa (fun x => ∀ y, q x y)) := by
  eff_intro X _ q _
  esa_via fun x => ¬ ∃ y, ¬ q x y
  · esa_eff
  · simp

@[effect] theorem real_le :
    Can (ECODE X, SAINPUT f g : X → ℝ, esa (fun x => f x ≤ g x)) := by
  eff_intro X _ f _ g _
  esa_via fun x => ¬ g x < f x
  · esa_eff
  · simp

@[effect] theorem real_eq :
    Can (ECODE X, SAINPUT f g : X → ℝ, esa (fun x => f x = g x)) := by
  eff_intro X _ f _ g _
  esa_via fun x => f x ≤ g x ∧ g x ≤ f x
  · esa_eff
  · ext; exact le_antisymm_iff.symm

@[effect] theorem ne :
    Can (ECODE X, ALL (Y : Type) (f g : X → Y),
      esa (fun x => f x = g x) ⟶ₑ esa (fun x => f x ≠ g x)) := by
  unfold Ne
  esa_eff

/-! ## Conditional functions -/

theorem split :
    Can (ECODE X Y, SAINPUT p : X → Prop, ALL f : X → Y,
      esa (fun z : Subtype p => f z.val) ⟶ₑ
      esa (fun z : {x // ¬ p x} => f z.val) ⟶ₑ esa f) := by
  eff_intro X _ Y _ p _ f _ _
  let g : Subtype p → Y := fun z => f z.val
  let h : {x // ¬ p x} → Y := fun z => f z.val
  eff_have : esa g
  · unfold g
    eff
  eff_have : esa h
  · unfold h
    eff
  eff_apply of_eval
  eff_intro q
  eff_apply real_graph
  esa_via fun z => (∃ hp : p z.1, eval (g ⟨z.1,hp⟩) q = z.2) ∨
    ∃ hp : ¬ p z.1, eval (h ⟨z.1,hp⟩) q = z.2
  · esa_eff
  · ext z
    unfold g h
    by_cases hp : p z.1 <;> simp [hp]

@[effect] theorem dif :
    Can (ECODE X Y, SAINPUT p : X → Prop,
      ALL (f : ∀ x, p x → Y) (g : ∀ x, ¬ p x → Y) [DecidablePred p],
      esa (fun z : Subtype p => f z.val z.property) ⟶ₑ
      esa (fun z : {x // ¬ p x} => g z.val z.property) ⟶ₑ
      esa (fun x => dite (p x) (f x) (g x))) := by
  eff_intro X _ Y _ p _ f g _ _ _
  eff_apply split X Y p
  · eff
  · esa_via fun z => f z.val z.property
    · eff
    · funext z; exact (dite_eq_left z.property).symm
  · esa_via fun z => g z.val z.property
    · eff
    · funext z; exact (dite_eq_right z.property).symm

@[effect] theorem cond :
    Can (ECODE X Y, SAINPUT p : X → Prop, SAINPUT f g : X → Y,
      ALL [DecidablePred p], esa (fun x => if p x then f x else g x)) := by
  eff_intro X _ Y _ p _ f _ g _ _
  eff_change esa (fun x => if _ : p x then f x else g x)
  esa_eff

end esa

/-! ## Task wrappers -/

/-- Eta-expand an `ETask` to treat the definition as atomic for
automation (don't expand through to subtask conclusions). -/
scoped macro "boxE[" t:term "]" : term =>
  `(ETask.mk (ETask.criterion $t))

namespace Tactic

open Lean Meta

meta def unboxTask (A : Expr) : MetaM Expr := do
  let t ← whnfD A
  if t.isAppOfArity ``ETask.mk 1 &&
      t.appArg!.isAppOfArity ``ETask.criterion 1 then
    return ← normalize t.appArg!.appArg!
  throwError "expected eta-expanded task"

/-- Unbox one level (task wrapped by `boxE` or like `esa`). -/
elab &"eff_unbox" h:(effLoc)? : tactic =>
  holeTactic fun hole => changeTask hole (fun e => unboxTask e) (readLoc h)

end Tactic

/-! ## Equality and quantification -/

/-- Semialgebraic description of equality. -/
def saEq (X : Type) [SACode X] := boxE[esa (fun z : X × X => z.1 = z.2)]

/-- Projection over X. -/
def saQuant (X : Type) [SACode X] := boxE[
  ECODE D, SAINPUT p : D × X → Prop,
  esa (fun d => ∃ x, p (d,x))]

namespace esa
variable [ESABase]

@[effect 900] theorem eq :
    Can (ECODE D X, saEq X ⟶ₑ SAINPUT f g : D → X,
      esa (fun d => f d = g d)) := by
  eff_intro D _ X _ h f _ g _
  eff_unbox at h
  esa_eff

omit [ESABase] in
@[effect 900] theorem ex :
    Can (ECODE D X, saQuant X ⟶ₑ ALL p : D → X → Prop,
      esa (fun z : D × X => p z.1 z.2) ⟶ₑ esa (fun d => ∃ x, p d x)) := by
  eff_intro D _ X _ h p _
  eff_unbox at h
  eff_apply h D (fun z => p z.1 z.2)
  eff

@[effect 900] theorem all :
    Can (ECODE D X, saQuant X ⟶ₑ ALL p : D → X → Prop,
      esa (fun z : D × X => p z.1 z.2) ⟶ₑ esa (fun d => ∀ x, p d x)) := by
  eff_intro D _ X _ _ p _
  esa_via fun d => ¬ ∃ x, ¬ p d x
  · esa_eff
  · simp

/-- Build an esa map via a binary predicate defining its graph. -/
theorem via_graph :
    Can (ECODE D X, saQuant X ⟶ₑ ALL (f : D → X) (p : D → X → Prop),
      esa (fun z : D × X => p z.1 z.2) ⟶ₑ
      ALL _h : ∀ d x, p d x ↔ f d = x,
      esa f) := by
  eff_intro D _ X _ _ f p _ h
  eff_apply of_eval
  eff_intro q
  eff_apply real_graph
  esa_via fun z => ∃ x, p z.1 x ∧ eval x q = z.2
  · esa_eff
  · simp [h]

theorem of_graph :
    Can (ECODE D X, saQuant X ⟶ₑ ALL f : D → X,
      esa (fun z : D × X => f z.1 = z.2) ⟶ₑ esa f) := by
  eff_intro D _ X _ _ f _
  eff_apply via_graph D X f (fun d x => f d = x) (fun _ _ => Iff.rfl)
  · eff
  · eff

end esa

namespace saQuant
variable [ESABase]

@[effect] theorem unit : Can (saQuant Unit) := by
  eff_unbox
  eff_intro D _ p _
  esa_via fun d => p (d,())
  · esa_eff
  · ext; exact ⟨fun h => ⟨(),h⟩, fun ⟨_,h⟩ => h⟩

@[effect] theorem prop : Can (saQuant Prop) := by
  eff_unbox
  eff_intro D _ p _
  esa_via fun d => p (d,True) ∨ p (d,False)
  · esa_eff
  · ext d
    constructor
    · exact fun h => h.elim (fun h => ⟨_,h⟩) fun h => ⟨_,h⟩
    rintro ⟨x,h⟩
    rcases Classical.prop_complete x with rfl|rfl
    · exact .inl h
    · exact .inr h

@[effect] theorem real : Can (saQuant ℝ) := by
  eff_unbox
  esa_eff

theorem of_surjective :
    Can (ECODE X Y, SAINPUT f : X → Y, ALL _h : Function.Surjective f,
      saQuant X ⟶ₑ saQuant Y) := by
  eff_intro X _ Y _ f _ hf _
  eff_unbox
  eff_intro D _ p _
  esa_via fun d => ∃ x, p (d,f x)
  · esa_eff
  · ext d; exact (hf.exists (p := fun y => p (d,y))).symm

@[effect] theorem prod :
    Can (ECODE X Y, saQuant X ⟶ₑ saQuant Y ⟶ₑ saQuant (X × Y)) := by
  eff_intro X _ Y _ _ _
  eff_unbox
  eff_intro D _ p _
  esa_via fun d => ∃ x y, p (d,x,y)
  · esa_eff
  · simp

@[effect] theorem complex : Can (saQuant ℂ) := by
  eff_apply of_surjective (ℝ × ℝ) ℂ (fun z => Complex.mk z.1 z.2)
    (fun z => ⟨(z.re,z.im),rfl⟩)
  · esa_eff
  · eff

@[effect] theorem subtype :
    Can (ECODE X, saQuant X ⟶ₑ SAINPUT p : X → Prop, saQuant (Subtype p)) := by
  eff_intro X _ _ p _
  eff_unbox
  eff_intro D _ q _
  esa_via fun d => ∃ x, ∃ h : p x, q (d,⟨x,h⟩)
  · esa_eff
  · simp [Subtype.exists]

end saQuant

namespace saEq
variable [ESABase]

@[effect] theorem unit : Can (saEq Unit) := by
  eff_unbox
  esa_via fun _ => True
  · esa_eff
  · simp

@[effect] theorem real : Can (saEq ℝ) := by
  eff_unbox
  esa_eff

@[effect] theorem prop : Can (saEq Prop) := by
  eff_unbox
  esa_via fun z => z.1 ↔ z.2
  · esa_eff
  · simp [eq_iff_iff]

theorem of_injective :
    Can (ECODE X Y, SAINPUT f : X → Y, ALL _h : Function.Injective f,
      saEq Y ⟶ₑ saEq X) := by
  eff_intro X _ Y _ f _ hf _
  eff_unbox
  esa_via fun z => f z.1 = f z.2
  · esa_eff
  · simp [hf.eq_iff]

@[effect] theorem prod :
    Can (ECODE X Y, saEq X ⟶ₑ saEq Y ⟶ₑ saEq (X × Y)) := by
  eff_intro X _ Y _ _ _
  eff_unbox
  esa_via fun z => z.1.1 = z.2.1 ∧ z.1.2 = z.2.2
  · esa_eff
  · simp only [Prod.ext_iff]

@[effect] theorem complex : Can (saEq ℂ) := by
  eff_unbox
  esa_via fun z => z.1.re = z.2.re ∧ z.1.im = z.2.im
  · esa_eff
  · simp only [Complex.ext_iff]

@[effect] theorem subtype :
    Can (ECODE X, saEq X ⟶ₑ ALL p : X → Prop, saEq (Subtype p)) := by
  eff_intro X _ _ p
  eff_apply of_injective _ X Subtype.val Subtype.val_injective
  · esa_eff
  · eff

end saEq

namespace esa
variable [ESABase]

@[effect] theorem ofReal :
    Can (ECODE X, SAINPUT f : X → ℝ, esa (fun x => (f x : ℂ))) := by
  eff_intro X _ f _
  eff_change esa (fun x => Complex.mk (f x) 0)
  esa_eff

/-- Decide a first-order sentence. -/
theorem decide : Can (ALL p : Prop, esaC p ⟶ₑ getE p) := ESABase.decide

@[effect] theorem can_eq_point :
    Can (ECODE X, ALL [SACoord X], saEq X ⟶ₑ decEqE (SAPoint X)) := by
  eff_intro X _ _ _ x y
  eff_via x.val = y.val
  · eff_apply decide
    esa_eff
  · simp only [SAPoint.ext_iff]

@[effect] theorem can_eq_map :
    Can (ECODE X Y, ALL [SACoord X] [SACoord Y],
      saQuant X ⟶ₑ saEq Y ⟶ₑ decEqE (SAMap X Y)) := by
  eff_intro X _ Y _ _ _ _ _ f g
  eff_via ∀ x : X, f x = g x
  · eff_apply decide
    esa_eff
  · simp only [SAMap.ext_iff, funext_iff]

/-- Decide extensional equality on unbundled effective maps. -/
theorem can_eq :
    Can (ECODE X Y, saQuant X ⟶ₑ saEq Y ⟶ₑ
      SAINPUT f g : X → Y, getE (f = g)) := by
  eff_intro X _ Y _ _ _ f _ g _
  eff_via ∀ x : X, f x = g x
  · eff_apply decide
    esa_eff
  · simp only [funext_iff]

end esa

theorem ESACombinators.assemblyStep [ESABase] : ESACombinators := inferInstance

end OAI.NumberTheory.Transcendence.Effective
