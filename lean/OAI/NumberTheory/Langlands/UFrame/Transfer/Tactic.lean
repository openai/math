module

public import OAI.NumberTheory.Langlands.UFrame.Germ

/-!
# Transfer for germs

`ultra` converts formulas on `UFrame.Germ` to AE formulas on representatives, much as
`norm_cast` transports formulas across a coercion. Import
`OAI.NumberTheory.Langlands.UFrame.Transfer.Ultra` rather than
this file to also get the basic rules.

Implementation: an attribute indexes rewrite rules, usually of shape

* `op (U.cls x) (U.cls y) = U.cls (...)`, or
* `relation (U.cls x) (U.cls y) ↔ ∀ᶠ i in U.f, ...`.

Normalization is recursive on the input, guided at each node by the expected RHS head
symbol (e.g. `cls` or `Eventually`). For quantifiers we first normalize the body applied to
the class of an arbitrary sequence `x`; from the resulting AE condition required of `x`
we reconstruct the pointwise predicate by abstracting `x i`, and use Łoś.
-/

public section

open Filter

namespace OAI.NumberTheory.Langlands.UFrame.Transfer

variable {I : Type*} {U : UFrame I}

lemma exists_eq {X : I → Type*} [∀ i, Nonempty (X i)] {p : U.Germ X → Prop}
    (q : ∀ i, X i → Prop)
    (h : ∀ x, p (U.cls x) = (∀ᶠ i in U.f, q i (x i))) :
    (∃ a, p a) = (∀ᶠ i in U.f, ∃ t, q i t) := by
  rw [U.cls_surjective.exists, U.eventually_exists]
  simp only [h]

lemma forall_eq {X : I → Type*} [∀ i, Nonempty (X i)] {p : U.Germ X → Prop}
    (q : ∀ i, X i → Prop)
    (h : ∀ x, p (U.cls x) = (∀ᶠ i in U.f, q i (x i))) :
    (∀ a, p a) = (∀ᶠ i in U.f, ∀ t, q i t) := by
  rw [U.cls_surjective.forall, U.eventually_forall]
  simp only [h]

lemma imp_eq {a b : Prop} {p q : I → Prop} (ha : a = (∀ᶠ i in U.f, p i))
    (hb : b = (∀ᶠ i in U.f, q i)) :
    (a → b) = (∀ᶠ i in U.f, p i → q i) := by
  rw [ha, hb, Ultrafilter.eventually_imp]

lemma not_eq {a : Prop} {p : I → Prop} (ha : a = (∀ᶠ i in U.f, p i)) :
    (¬ a) = (∀ᶠ i in U.f, ¬ p i) := by rw [ha, Ultrafilter.eventually_not]

meta section
open Lean Meta Elab Tactic

structure Rule where
  decl : Name
  src : Name -- anonymous if variable
  tgt : Name
  args : Array (Nat × Name) -- expected lambda arity and body head
  deriving Inhabited

abbrev Rules := NameMap (NameMap (List Rule)) -- target then source

initialize ext : SimpleScopedEnvExtension Rule Rules ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun s r =>
      let m := s.getD r.tgt {}
      s.insert r.tgt (m.insert r.src (r :: m.getD r.src []))
  }

def parseRule (e : Expr) : MetaM (Expr × Expr × Bool) := do
  if let some (_, l, r) := e.eq? then return (l, r, false)
  if let some (l, r) := e.iff? then return (l, r, true)
  throwError "ultra_rule expected Eq or Iff, got {e}"

def ruleArg : Expr → Nat × Name
  | .lam _ _ b _ => let (n, tgt) := ruleArg b; (n+1, tgt)
  | a => (0, a.getAppFn.constName?.getD .anonymous)

/--
Normalization rule for `ultra`, oriented left to right. Use a public lemma of shape

* `op (U.cls x) (U.cls y) = U.cls (...)`, or
* `relation (U.cls x) (U.cls y) ↔ ∀ᶠ i in U.f, ...`.

Any number of arguments is OK; those with head `cls` on the LHS are recursively normalized.
These can also have shape `fun ... => U.cls ...`.
Arguments must be non-dependent from the first such. Use no hypotheses, no metavars after
matching LHS; rules matched by head constant; avoid overlap.

More generally you can introduce new normal forms via lemmas: the RHS head must be a
dedicated constructor like `cls`; you can also use an unconditional fallback rule of shape
`x = ctor (...)`.
-/
initialize registerBuiltinAttribute {
  name := `ultra_rule
  descr := "normalization rule for ultra"
  add := fun decl _ k => MetaM.run' do
    let r ← forallTelescope (← getConstInfo decl).type fun _ type => do
      let (l, r, _) ← parseRule type
      let some tgt := r.getAppFn.constName? | throwError "ultra_rule expected RHS head symbol"
      let src := l.getAppFn.constName?.getD .anonymous
      unless !src.isAnonymous || l.isFVar do
        throwError "ultra_rule expected LHS head symbol or variable"
      let args := l.getAppArgs.map ruleArg
      return { decl, src, tgt, args : Rule }
    ext.add r k
}

initialize registerTraceClass `OAI.NumberTheory.Langlands.UFrame.Transfer

-- The normal form and a proof of equality to it.
structure Result where
  rhs : Expr
  proof : Expr

abbrev Cache := Std.HashMap (Name × Expr) (Except Exception Result)
abbrev M := StateRefT Cache MetaM
abbrev ResultFn := Name → Expr → M Result

def ofProof (proof : Expr) : MetaM Result := do
  let some (_, _, rhs) := (← inferType proof).eq?
    | throwError "expected equality proof, got {proof}"
  return { proof, rhs }

-- When leaving an increased MCtx depth
def closeResult (r : Result) : MetaM Result := do
  unless ← processPostponed false do throwError "ultra: unresolved universe constraint"
  let proof ← instantiateMVars r.proof
  let rhs ← instantiateMVars r.rhs
  if proof.hasExprMVar || rhs.hasExprMVar || (← hasAssignableMVar proof) ||
      (← hasAssignableMVar rhs) then
    throwError "ultra: unassigned metavariable (try a fully elaborated context)"
  return { proof, rhs }

-- Match rewrite lemma against the term with children already normalized.
def applyLemma (r : Rule) (e : Expr) (h? : Option Expr) : MetaM Result := withNewMCtxDepth do
  let c ← mkConstWithFreshMVarLevels r.decl
  let (xs, bis, type) ← forallMetaTelescope (← inferType c)
  let (lhs, rhs, iff) ← parseRule type
  unless ← isDefEq lhs e do throwError "rule lhs {lhs} does not match {e}"
  -- e.g. class arguments not determined by defeq alone
  for x in xs, bi in bis do
    if bi.isInstImplicit && !(← x.mvarId!.isAssigned) then
      let inst ← synthInstance (← instantiateMVars (← inferType x))
      unless ← isDefEq x inst do throwError "instance mismatch"
  let mut proof ← instantiateMVars (mkAppN c xs)
  if ← hasAssignableMVar proof then throwError "unassigned argument of {r.decl}"
  let rhs ← instantiateMVars rhs
  if iff then proof := mkApp3 (mkConst ``propext) e rhs proof
  if let some h := h? then proof ← mkEqTrans h proof
  closeResult { rhs, proof }

-- Normalize an argument expected to have shape `fun x₁ ... xₙ => tgt ...`.
def visitArg (visit : ResultFn) (tgt : Name) (e : Expr) : Nat → M Result
  | 0 => visit tgt e
  | n+1 => withIncRecDepth do
    let .forallE name dom body bi ← whnf (← inferType e)
      | throwError "expected a function; got {e}"
    let (rhs, h) ← withLocalDecl name bi dom fun x => do
      let res ← (visitArg visit tgt (mkApp e x) n).run' {}
      return (← mkLambdaFVars #[x] res.rhs, ← mkLambdaFVars #[x] res.proof)
    let proof ← mkAppOptM ``funext #[dom, mkLambda name .default dom body, e, rhs, h]
    return { rhs, proof }

def byRule (visit : ResultFn) (rs : Rules) (e : Expr) (r : Rule) : M Result := do
  if r.src.isAnonymous then return ← applyLemma r e none
  unless e.getAppNumArgs == r.args.size do throwError "wrong number of arguments"
  let mut f := e.getAppFn
  let mut h? := none
  for (n, tgt) in r.args, a in e.getAppArgs do
    if rs.contains tgt then
      unless (← whnfD (← inferType f)).arrow?.isSome do
        throwError "dependent function {f}"
      let res ← visitArg visit tgt a n
      let h ← match h? with
        | none => mkCongrArg f res.proof
        | some h => mkCongr h res.proof
      h? := some h
      f := mkApp f res.rhs
    else
      if let some h := h? then h? := some (← mkCongrFun h a)
      f := mkApp f a
  applyLemma r f h?

def byQuantifier (visit : ResultFn) (lem : Name) (ty p : Expr) : MetaM Result := do
  let ty ← whnfR ty
  unless ty.isAppOf ``Germ do throwError "ultra: expected quantifier over Germ, got {ty}"
  let #[idx, u, x] := ty.getAppArgs | throwError "ultra: malformed Germ"
  let seq := mkForall `i .default idx (mkApp x (.bvar 0))
  let (q, h) ← withLocalDeclD `a seq fun a => do
    let cls ← mkAppM ``cls #[u, a]
    let res ← (visit ``Filter.Eventually (p.beta #[cls])).run' {}
    let #[idx', cond, _] := res.rhs.getAppArgs | throwError "ultra: malformed Eventually"
    unless ← isDefEq idx idx' do throwError "ultra: quantifier index mismatch"
    let q ← withLocalDeclD `i idx fun i => do
      let xi := mkApp x i
      withLocalDeclD `t xi fun t => do
        let ai := mkApp a i
        let body ← Core.betaReduce (mkApp cond i)
        let body := body.replace fun e => if e == ai then some t else none
        if body.containsFVar a.fvarId! then
          throwError "ultra: cannot abstract pointwise body: {body}"
        check body
        mkLambdaFVars #[i, t] body
    return (q, ← mkLambdaFVars #[a] res.proof)
  ofProof (← mkAppOptM lem #[idx, u, x, none, p, q, h])

def byFormula (visit : ResultFn) (e : Expr) : M Result := do
  if e.isForall then
    let a := e.bindingDomain!
    if ← isProp a then
      let b := e.bindingBody!
      if b.hasLooseBVars then throwError "ultra: dependent implication not supported"
      let ra ← visit ``Filter.Eventually a
      if b.isConstOf ``False then
        return ← ofProof (← mkAppM ``not_eq #[ra.proof])
      let rb ← visit ``Filter.Eventually b
      return ← ofProof (← mkAppM ``imp_eq #[ra.proof, rb.proof])
    let p := mkLambda e.bindingName! .default a e.bindingBody!
    byQuantifier visit ``forall_eq a p
  else
    let #[a, p] := e.getAppArgs | throwError "ultra: malformed Exists"
    byQuantifier visit ``exists_eq a p

def step (rs : Rules) (visit : ResultFn) (tgt : Name) (e : Expr) : M Result := do
  if e.isAppOf tgt then return ⟨e, ← mkEqRefl e⟩
  if tgt == ``Filter.Eventually && (e.isForall || e.isAppOf ``Exists) then
    unless ← isProp e do throwError "ultra expected proposition"
    return ← byFormula visit e
  let rules := rs.getD tgt {}
  let keyed := ((e.getAppFn.constName?).map (rules.getD · [])).getD []
  for r in keyed ++ rules.getD .anonymous [] do
    try
      let res ← byRule visit rs e r
      trace[OAI.NumberTheory.Langlands.UFrame.Transfer] "rule {r.decl} at {e}"
      return res
    catch ex =>
      trace[OAI.NumberTheory.Langlands.UFrame.Transfer]
        "rule {r.decl} failed at {e}: {ex.toMessageData}"
  throwError "ultra could not reduce to {tgt} (try set_option trace.OAI.NumberTheory.Langlands.UFrame.Transfer true): {e}"

partial def visit (rs : Rules) (tgt : Name) (e : Expr) : M Result :=
  withIncRecDepth do
    let e := e.consumeMData.headBeta
    let key := (tgt, e)
    let result ← match (← get)[key]? with
      | some result => pure result
      | none =>
        let result ← observing (step rs (visit rs) tgt e)
        modify (·.insert key result)
        pure result
    match result with
    | .ok x => return x
    | .error ex => throw ex

def normalize (e : Expr) : MetaM Result := withNewMCtxDepth do
  unless ← isProp e do throwError "ultra: expected proposition"
  let rs := ext.getState (← getEnv)
  let res ← withTransparency .instances <|
    (visit rs ``Filter.Eventually e).run' {}
  let res ← closeResult res
  return { res with rhs := ← Core.betaReduce res.rhs }

/--
`ultra` lowers the goal (a formula on `U.Germ` elements) to an eventual statement.
`ultra [h₁, h₂] with i h₁ h₂` gives the pointwise goal with index i, using hypotheses (or
proof terms) as pointwise hypotheses. You can also use `ultra at h` to lower a hypothesis.

The formulas can already include eventual statements. They can use ∀ ∃ over `U.Germ X`
if `[∀ i, Nonempty (X i)]` is available. Constants or external propositions should be
wrapped in `∀ᶠ` (except the `False` in a negation). Unrecognized terms (but not atomic formulas)
fall back to default representatives `x.rep i`. See `ultra_rule` to add rules.
-/
syntax (name := ultraTac) &"ultra" (" [" term,* "]")? (" with" (ppSpace colGt ident)+)? : tactic

syntax (name := ultraAtTac) &"ultra" " at " ident : tactic

elab_rules : tactic
  | `(tactic| ultra $[[$hs,*]]? $[with $ns*]?) => withMainContext do
    let g ← getMainGoal
    let hs ← (hs.map (·.getElems) |>.getD #[]).mapM fun h => do
      let v ← elabTerm h none
      let v ← instantiateMVars v
      unless ← isProp (← inferType v) do throwErrorAt h "expected a proof"
      if v.hasExprMVar then throwErrorAt h "provide a closed proof"
      pure v
    let ty ← instantiateMVars (← mkArrowN (← hs.mapM (fun h => inferType h)) (← g.getType))
    if ty.hasExprMVar then throwError "ultra: goal contains metavariables"
    let res ← normalize ty
    let g' ← mkFreshExprSyntheticOpaqueMVar res.rhs (← g.getTag)
    g.checkNotAssigned `ultra
    g.assign (mkAppN (← mkEqMPR res.proof g') hs)
    if let some ns := ns then
      let [goal] ← g'.mvarId!.apply (← mkConstWithFreshMVarLevels ``Filter.Eventually.of_forall)
        | throwError "ultra: failed to create pointwise goal"
      let (_, goal) ← goal.introN ns.size (ns.toList.map (·.getId))
      replaceMainGoal [goal]
    else replaceMainGoal [g'.mvarId!]
  | `(tactic| ultra at $h) => withMainContext do
    let f ← getFVarId h
    let ty ← instantiateMVars (← f.getType)
    if ty.hasExprMVar then throwError "ultra: metavariable in hypothesis"
    let res ← normalize ty
    let pr ← mkEqMP res.proof (mkFVar f)
    let g ← (← getMainGoal).assert (← f.getDecl).userName res.rhs pr
    let (_, g) ← g.intro1P
    replaceMainGoal [← g.tryClear f]

end
end OAI.NumberTheory.Langlands.UFrame.Transfer
