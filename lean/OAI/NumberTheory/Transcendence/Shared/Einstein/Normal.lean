module

public import OAI.NumberTheory.Transcendence.Shared.Einstein.Certificates

/-!
# Normalizing a contraction

This file builds, on each side,
* a representation, with world type a tree like `(Σ i, ...) × ...`;
* a normal form parameterizing worlds, a telescope of variables and residual
  hypotheses, and a multiplication-tree expression for the weight;
* a dependent eliminator for the parameterization, with definitional
  computation rule.

The last item makes it easy to map world to corresponding world, given
a matching of the normal forms. Even with dependent sums and delta reductions
we don't need explicit index coercions or transport lemmas to show this is a
bijection.
-/

public meta section

namespace OAI.NumberTheory.Transcendence.Shared.Einstein
open Lean Meta Qq

structure Scalars where
  u : Level
  ty : Expr
  inst : Expr
  mul : Expr
  zero : Expr
  one : Expr
  addComm : Expr

private def mkScalarsQ {u : Level} (R : Q(Type u)) (inst : Q(CommSemiring $R)) : Scalars where
  u := u
  ty := R
  inst := inst
  mul := q(HMul.hMul : $R → $R → $R)
  zero := q((0 : $R))
  one := q((1 : $R))
  addComm := q(inferInstance : AddCommMonoid $R)

def mkScalars (ty : Expr) : MetaM Scalars := do
  let u ← getDecLevel ty
  let inst ← instantiateMVars (← synthInstance (mkApp (mkConst ``CommSemiring [u]) ty))
  if inst.hasExprMVar then throwError "Unresolved metavariable in CommSemiring instance"
  return mkScalarsQ (u := u) ty inst

def Scalars.base (s : Scalars) (n : Name) (ls : List Level := []) : Expr :=
  mkApp2 (mkConst n (s.u :: ls)) s.ty s.inst

/-- Test definitional equality; no unification intended. -/
def same (x y : Expr) : MetaM Bool :=
  if x == y then return true
  else withNewMCtxDepth (checkpointDefEq (isDefEq x y) (mayPostpone := false))

/-- Field of an assignment telescope. -/
structure Slot where
  var : Expr
  name : Name
  type : Expr
  /-- `type` lives in `Sort level`. -/
  level : Level
  deriving Inhabited

def freshSlot (name : Name) (type : Expr) (level : Level) : MetaM Slot := do
  return { var := mkFVar (← mkFreshFVarId), name, type, level }

universe u

def withSlots {m : Type → Type u} [Monad m] [MonadControlT MetaM m]
    [MonadLiftT MetaM m] {α : Type} (xs : Array Slot) (k : m α) : m α := do
  let lctx := xs.foldl (fun l x => l.mkLocalDecl x.var.fvarId! x.name x.type) (← (getLCtx : MetaM _))
  withLCtx lctx (← getLocalInstances) k

/-- Abstract a closed (no loose bvars) expression over a telescope.
No metavariable in it can have the telescope variables in its context. -/
private def bindSlots (forallMode : Bool) (xs : Array Slot) (body : Expr) : Expr := Id.run do
  if xs.isEmpty then return body
  let vars := xs.map Slot.var
  let mut out := body.abstract vars
  for i in (Array.range xs.size).reverse do
    let x := xs[i]!
    out := (if forallMode then mkForall else mkLambda)
      x.name .default (x.type.abstractRange i vars) out
  return out

def lambdaSlots := bindSlots false
def forallSlots := bindSlots true

inductive Weight
  | atom (x : Expr)
  | unit
  | mul (l r : Weight)
  deriving Inhabited

def Weight.expr (s : Scalars) : Weight → Expr
  | .atom x => x
  | .unit => s.one
  | .mul l r => mkApp2 s.mul (l.expr s) (r.expr s)

def Weight.map (f : Expr → Expr) : Weight → Weight
  | .atom x => .atom (f x)
  | .unit => .unit
  | .mul l r => .mul (l.map f) (r.map f)

def Weight.atoms (t : Weight) : Array Expr :=
  go #[] t
where
  go (acc : Array Expr) : Weight → Array Expr
    | .atom x => acc.push x
    | .unit => acc
    | .mul l r => go (go acc l) r

structure Realization where
  level : Level -- world : Type level
  world : Expr
  wt : Expr -- world → R
  value : Expr
  proof : Expr -- Rep world wt value
  deriving Inhabited

def Realization.args (r : Realization) : Array Expr := #[r.world, r.wt, r.value, r.proof]

structure Pattern where
  vs : Array Slot -- Type telescope
  hs : Array Slot -- propositions in vs
  point : Expr -- a world, for each vs, hs
  weight : Weight -- in vs; evaluates defeq wt(point)
  deriving Inhabited

def Pattern.slots (p : Pattern) : Array Slot := p.vs ++ p.hs

def Pattern.vars (p : Pattern) : Array Expr := p.slots.map Slot.var

structure Normal where
  repr : Realization
  pat : Pattern
  /-- Given `motive : world → Sort u` and code for the pattern case,
  return an eliminator computing definitionally on the pattern. -/
  elim : (u : Level) → (motive : Expr) → (patternCase : Expr) → Expr

/-! ## Parse to representation plus naïve pattern (no transports needed) -/

private structure Parsed where
  repr : Realization
  pat : Pattern
  /-- Projections of the parameters from a world term.
  Just paths, independent of the context. -/
  paths : Expr → (Array Expr × Array Expr)
  deriving Inhabited

/-- Reuse certificate world and weight expressions verbatim in the parent. -/
private def realize (level : Level) (s : Scalars) (name : Name) (levels : List Level)
    (args : Array Expr) : MetaM Realization := do
  let proof := mkAppN (s.base name levels) args
  let type := (← getConstInfo name).instantiateTypeLevelParams (s.u :: levels)
  let result := type.getForallBody.instantiateRev proof.getAppArgs
  let #[_, _, world, wt, value] := result.getAppArgs
    | throwError "Unexpected Einstein certificate signature"
  return { level := level.normalize, world, wt, value, proof }

/-- Assemble a term of the given two-field structure type. -/
private def pair (type : Expr) (ctor : Name) (a b : Expr) : Expr :=
  mkApp2 (mkAppN (mkConst ctor type.getAppFn.constLevels!) type.getAppArgs) a b

private def parseAtom (s : Scalars) (e : Expr) (one : Bool) : MetaM Parsed := do
  return {
    repr := ← realize .zero s ``repAtom [] #[e]
    pat := ⟨#[], #[], q(()), if one then .unit else .atom e⟩
    paths := fun _ => (#[], #[])
  }

private def parseMul (s : Scalars) (a b : Parsed) : MetaM Parsed := do
  let v := a.repr.level
  let w := b.repr.level
  let repr ← realize (.max v w) s ``repMul [v, w] (a.repr.args ++ b.repr.args)
  return {
    repr
    pat := {
      vs := a.pat.vs ++ b.pat.vs
      hs := a.pat.hs ++ b.pat.hs
      point := pair repr.world ``Prod.mk a.pat.point b.pat.point
      weight := .mul a.pat.weight b.pat.weight
    }
    paths := fun p =>
      let (vs, hs) := a.paths (.proj ``Prod 0 p)
      let (ws, ks) := b.paths (.proj ``Prod 1 p)
      (vs ++ ws, hs ++ ks)
  }

private def parseGuard (s : Scalars) (p d : Expr) (a : Parsed) : MetaM Parsed := do
  let v := a.repr.level
  let repr ← realize v s ``repGuard [v] (#[p, d] ++ a.repr.args)
  let h ← freshSlot `h p .zero
  return {
    repr
    pat := { a.pat with
      hs := #[h] ++ a.pat.hs
      point := pair repr.world ``Subtype.mk a.pat.point h.var
    }
    paths := fun t =>
      let (vs, hs) := a.paths (.proj ``Subtype 0 t)
      (vs, #[.proj ``Subtype 1 t] ++ hs)
  }

/-- Head beta through annotations on the spine of applications. -/
private partial def headBeta (e : Expr) : MetaM Expr := withIncRecDepth do
  checkSystem "Einstein"
  let e := e.consumeMData
  if let .mdata _ b := e.getAppFn then return ← headBeta (mkAppN b e.getAppArgs)
  if e.isHeadBetaTarget then return ← headBeta e.headBeta
  return e

private def parseSum (s : Scalars) (v : Level) (i : Slot) (set : Expr) (a : Parsed) :
    MetaM Parsed := do
  let set ← headBeta set
  let univ := set.isAppOfArity ``Finset.univ 2
  let w := a.repr.level
  let repr ← realize (.max v w) s (if univ then ``repSumUniv else ``repSum) [v, w] <|
    #[i.type, if univ then set.appArg! else set] ++ a.repr.args.map (lambdaSlots #[i])
  let (j, hs) ← if univ then pure (i.var, a.pat.hs) else do
    -- The outer field is `{i // i ∈ set}`
    let type := repr.world.appFn!.appArg!
    let pred := (mkApp type.appArg! i.var).headBeta
    let h ← freshSlot `h pred .zero
    pure (pair type ``Subtype.mk i.var h.var, #[h] ++ a.pat.hs)
  return {
    repr
    pat := { a.pat with
      vs := #[i] ++ a.pat.vs
      hs
      point := pair repr.world ``Sigma.mk j a.pat.point
    }
    paths := fun p =>
      let fst := Expr.proj ``Sigma 0 p
      let (vs, hs) := a.paths (.proj ``Sigma 1 p)
      if univ then (#[fst] ++ vs, hs)
      else (#[.proj ``Subtype 0 fst] ++ vs, #[.proj ``Subtype 1 fst] ++ hs)
  }

private def isLit (e : Expr) (n : Nat) : Bool :=
  e.isAppOfArity ``OfNat.ofNat 3 && e.appFn!.appArg!.consumeMData.rawNatLit? == some n

/-- Parse visible contraction grammar, checking agreement on addition and multiplication. -/
private partial def parse (s : Scalars) (e0 : Expr) : MetaM Parsed := withIncRecDepth do
  checkSystem "Einstein"
  let e ← headBeta e0
  let a ← go e
  -- Keep the contracted value as in user input (localize defeq checks).
  return { a with repr.value := e }
where
  go (e : Expr) : MetaM Parsed := do
    if e.isAppOfArity ``Finset.sum 5 then
      let_expr Finset.sum I _ add set val := e | unreachable!
      unless ← withDefault (same add s.addComm) do
        throwError "Incompatible additive instance in {e}"
      let v := e.getAppFn.constLevels!.head!
      let name := if val.isLambda then val.bindingName! else `i
      let i ← freshSlot name I v.succ
      let a ← withSlots #[i] <| parse s (mkApp val i.var)
      return ← parseSum s v i set a
    if e.isAppOfArity ``HMul.hMul 6 then
      let head := e.appFn!.appFn!
      unless ← withDefault (same head s.mul) do
        throwError "Expected homogeneous multiplication of the CommSemiring in {e}"
      return ← parseMul s (← parse s e.appFn!.appArg!) (← parse s e.appArg!)
    if e.isAppOfArity ``ite 5 then
      let_expr ite _ p d x y := e | unreachable!
      if isLit (← headBeta y) 0 && (← withDefault (same y s.zero)) then
        return ← parseGuard s p d (← parse s x)
    parseAtom s e (← pure (isLit e 1) <&&> withDefault (same e s.one))

/-! ## Syntactic reductions on the terms in normal forms -/

private abbrev NormM := StateRefT (Std.HashMap ExprStructEq Expr) MetaM

private def prodProj? (e : Expr) : Option Expr :=
  match e with
  | .app f a =>
    if f.isAppOfArity ``Prod.fst 2 then select 0 a
    else if f.isAppOfArity ``Prod.snd 2 then select 1 a
    else none
  | .proj n i a => if n == ``Prod then select i a else none
  | _ => none
where
  select (i : Nat) (a : Expr) :=
    if a.isAppOfArity ``Prod.mk 4 then
      some (if i == 0 then a.appFn!.appArg! else a.appArg!)
    else
      none

/-- Clean annotations (mdata) and perform syntactic beta and Prod projection reduction. -/
private partial def clean (e : Expr) : NormM Expr := withIncRecDepth do
  if let some r := (← get).get? ⟨e⟩ then return r
  let e' ← e.consumeMData.traverseChildren clean
  let r ← match e' with
    | .app (.lam _ _ b _) a => clean (b.instantiate1 a)
    | _ => pure ((prodProj? e').getD e')
  modify (·.insert e r)
  return r

private def cleanWeight : Weight → NormM Weight
  | .atom x => return .atom (← clean x)
  | .unit => return .unit
  | .mul l r => return .mul (← cleanWeight l) (← cleanWeight r)

/-! ## Decomposition of parameters -/

/-- A decomposition into several slots. The projection expressions for
the slots are in the context of the original input. -/
private structure Decomp where
  slots : Array Slot
  pack : Expr
  projections : Array Expr
  deriving Inhabited

private partial def decomposeVar (name : Name) (type : Expr) (u : Level) (input : Expr) :
    NormM Decomp := withIncRecDepth do
  let type ← clean type
  let head := (← whnf type).consumeMData
  if head.isAppOfArity ``Prod 2 then
    let α := head.appFn!.appArg!
    let β := head.appArg!
    let levels := head.getAppFn.constLevels!
    let a ← decomposeVar (name.appendAfter "1") α levels[0]!.succ (.proj ``Prod 0 input)
    let b ← decomposeVar (name.appendAfter "2") β levels[1]!.succ (.proj ``Prod 1 input)
    return {
      slots := a.slots ++ b.slots
      pack := pair head ``Prod.mk a.pack b.pack
      projections := a.projections ++ b.projections
    }
  if head.isConstOf ``PUnit then
    return ⟨#[], mkConst ``PUnit.unit head.constLevels!, #[]⟩
  let s ← freshSlot name type u
  return ⟨#[s], s.var, #[input]⟩

private partial def decomposeProof (prop input : Expr) : NormM Decomp := withIncRecDepth do
  let prop ← clean prop
  if prop.isConstOf ``True then
    return ⟨#[], mkConst ``True.intro, #[]⟩
  if prop.isAppOfArity ``And 2 then
    let p := prop.appFn!.appArg!
    let q := prop.appArg!
    let a ← decomposeProof p (mkApp3 (mkConst ``And.left) p q input)
    let b ← decomposeProof q (mkApp3 (mkConst ``And.right) p q input)
    return {
      slots := a.slots ++ b.slots
      pack := mkApp4 (mkConst ``And.intro) p q a.pack b.pack
      projections := a.projections ++ b.projections
    }
  if let some (type, x, y) := prop.eq? then
    if x == y then
      return ⟨#[], mkApp2 (mkConst ``Eq.refl prop.getAppFn.constLevels!) type x, #[]⟩
    let head := (← whnf type).consumeMData
    if head.isAppOfArity ``Prod 2 then
      let α := head.appFn!.appArg!
      let β := head.appArg!
      let levels := head.getAppFn.constLevels!
      let fn := fun n => mkApp2 (mkConst n levels) α β
      let sub := fun u ty proj =>
        mkApp3 (mkConst ``Eq [Level.succ u]) ty (mkApp proj x) (mkApp proj y)
      let a ← decomposeProof (sub levels[0]! α (fn ``Prod.fst))
        (mkApp3 (fn ``fstEq) x y input)
      let b ← decomposeProof (sub levels[1]! β (fn ``Prod.snd))
        (mkApp3 (fn ``sndEq) x y input)
      return {
        slots := a.slots ++ b.slots
        pack := mkApp4 (fn ``Prod.ext) x y a.pack b.pack
        projections := a.projections ++ b.projections
      }
  let s ← freshSlot `h prop .zero
  return ⟨#[s], s.var, #[input]⟩

private def decompose (a : Parsed) : NormM Normal := do
  let w ← freshSlot `w a.repr.world a.repr.level.succ
  let (pathV, pathH) := a.paths w.var
  let mut vs := #[]
  let mut old := #[]
  let mut packs := #[]
  let mut projections := #[]
  for v in a.pat.vs, path in pathV do
    let d ← withSlots vs <|
      decomposeVar v.name (v.type.replaceFVars old packs) v.level path
    vs := vs ++ d.slots
    old := old.push v.var
    packs := packs.push d.pack
    projections := projections ++ d.projections
  let subst := (·.replaceFVars old packs)
  let (inputs, ds) := (← withSlots vs <| a.pat.hs.mapM fun h => do
    let input ← freshSlot `h (subst h.type) .zero
    return (input, ← decomposeProof input.type input.var)).unzip
  let hs := ds.flatMap Decomp.slots
  let point := a.pat.point.replaceFVars a.pat.vars (packs ++ ds.map Decomp.pack)
  let weight ← cleanWeight (a.pat.weight.map subst)
  return {
    repr := a.repr
    pat := { vs, hs, point, weight }
    -- Given a world, project variables, then project hypothesis proofs.
    -- This reconstructs the world definitionally by eta and proof irrelevance.
    elim := fun _ _ patternCase =>
      let body := mkAppN (lambdaSlots hs patternCase) (ds.flatMap Decomp.projections)
      let k := lambdaSlots (vs ++ inputs) body
      lambdaSlots #[w] (mkAppN k (projections ++ pathH))
  }

/-! ## Solving for a variable via a hypothesis -/

private structure Solution where
  h : Slot
  v : Slot
  e : Expr
  left : Bool -- h : v = e (else h : e = v)
  touched : Std.HashSet FVarId -- v and its transitive dependents among the variables

private def solve? (p : Pattern) : Option Solution := Id.run do
  for h in p.hs do
    if let some (_, x, y) := h.type.eq? then
      if let some s := attempt h x y true then return some s
      if let some s := attempt h y x false then return some s
  return none
where
  attempt (h : Slot) (x e : Expr) (left : Bool) : Option Solution := do
    let .fvar id := x | none
    let i ← p.vs.findIdx? (·.var == x)
    guard !(e.containsFVar id)
    let touched := p.vs.foldl (start := i+1) (init := ({id} : Std.HashSet FVarId)) fun set v =>
      if v.type.hasAnyFVar set.contains then set.insert v.var.fvarId! else set
    guard (touched.size == 1 || !(e.hasAnyFVar touched.contains))
    return { h, v := p.vs[i]!, e, left, touched }

/--
If h : e = v, to produce the eliminator after solving, we reduce
```
  ∀ v (h : e = v) (deps...), motive (point v h deps)
```
by equality induction. `e` depends only on the variables independent of v.
`deps` are just the variables and hypotheses depending on v. On the remaining
branch v := e, h := rfl, `deps` becomes `deps'`. So we can use the motive case
on the new pattern.
-/
private def transport (s : Solution) (deps deps' : Array Slot) (point : Expr)
    (sort : Level) (motive body : Expr) : Expr :=
  let result := forallSlots deps (mkApp motive point)
  let eq := mkApp (mkConst ``Eq [s.v.level]) s.v.type
  -- Binder type written without dependence on `deps` (even if
  -- the original equality type argument mentioned them).
  let hType := if s.left then mkApp2 eq s.v.var s.e else mkApp2 eq s.e s.v.var
  let family := lambdaSlots #[s.v, { s.h with type := hType }] result
  let branch := lambdaSlots deps' body
  let u := (deps.foldr (fun d l => mkLevelIMax' d.level l) sort).normalize
  let elim := mkConst (if s.left then ``recLeft else ``Eq.rec) [u, s.v.level]
  let pf := mkApp6 elim s.v.type s.e family branch s.v.var s.h.var
  mkAppN pf (deps.map Slot.var)

private def solutionStep (n : Normal) (s : Solution) : NormM Normal := do
  let rest := n.pat.vs.filter (·.var != s.v.var)
  let (depVars, indepVars) := rest.partition fun v => s.touched.contains v.var.fvarId!
  -- Re-declare dependent variables with v replaced by e.
  let mut old := #[s.v.var]
  let mut sub := #[s.e]
  let mut depVars' := #[]
  for d in depVars do
    let d' ← freshSlot d.name (← clean (d.type.replaceFVars old sub)) d.level
    old := old.push d.var
    sub := sub.push d'.var
    depVars' := depVars'.push d'
  let weight := n.pat.weight.map (·.replaceFVars old sub)
  let mut deps := depVars
  let mut deps' := depVars'
  let mut hs := #[]
  for h in n.pat.hs do
    if h.var == s.h.var then continue
    if h.type.hasAnyFVar s.touched.contains then
      let h' ← freshSlot h.name (← clean (h.type.replaceFVars old sub)) .zero
      old := old.push h.var
      sub := sub.push h'.var
      deps := deps.push h
      deps' := deps'.push h'
      hs := hs.push h'
    else
      hs := hs.push h
  let refl := mkApp2 (mkConst ``Eq.refl [s.v.level]) s.v.type s.e
  let point := n.pat.point.replaceFVars (old.push s.h.var) (sub.push refl)
  return {
    repr := n.repr
    pat := { vs := indepVars ++ depVars', hs, point, weight }
    elim := fun u mot patternCase =>
      n.elim u mot (transport s deps deps' n.pat.point u mot patternCase)
  }

private def finish (n : Normal) : NormM Normal := withSlots n.pat.vs do
  -- Remove any remaining reflexive equalities (doesn't change the
  -- pattern point definitionally; no change needed to the eliminator).
  let mut hs := #[]
  let mut old := #[]
  let mut sub := #[]
  for h in n.pat.hs do
    if let some (type, x, y) := h.type.eq? then
      if ← same x y then
        old := old.push h.var
        sub := sub.push (mkApp2 (mkConst ``Eq.refl h.type.getAppFn.constLevels!) type x)
        continue
    hs := hs.push h
  let point := n.pat.point.replaceFVars old sub
  return { n with pat := { n.pat with hs, point, weight := ← cleanWeight n.pat.weight } }

private def normalizeAux (a : Parsed) : NormM Normal := do
  let mut n ← decompose a
  for _ in [:n.pat.hs.size] do
    checkSystem "Einstein"
    let some s := solve? n.pat | break
    n ← solutionStep n s
  finish n

/-- Parse and normalize. Transparency setting for Prod recognition etc. -/
def normalize (s : Scalars) (e : Expr) : MetaM Normal := do
  (normalizeAux (← parse s e)).run' {}

end OAI.NumberTheory.Transcendence.Shared.Einstein
