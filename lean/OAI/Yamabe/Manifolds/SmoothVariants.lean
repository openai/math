module
public import Mathlib.Util.AddRelatedDecl
public import Mathlib.Data.Set.Function

namespace OAI

/-!
# Generating regularity lemmas

The attribute `@[aos]` specializes a lemma about regularity within a set to a
point, a whole set or the whole space. All variants are applications of the
original lemma. The optional arguments `A`, `O` and `Sm` select the desired
variants and can specify their names.
-/

public meta section
open Lean Meta Elab Mathlib.Tactic

namespace Yamabe.Manifolds.SmoothVariants

private inductive Mode | a | on | sm deriving BEq, Inhabited

private def Mode.all := #[a, «on», sm]

private def Mode.code : Mode → String
  | .a => "A"
  | .on => "O"
  | .sm => "Sm"

private def Mode.long : Mode → String
  | .a => "At"
  | .on => "On"
  | .sm => ""

private structure Variant where
  name : Name
  pred : Bool

/-- Identify variants of a Manifolds `W` declaration. Non-predicates unchanged
in mode O (since no specialization to univ). -/
private def variant? (env : Environment) (m : Mode) (src : Name) : Option Variant := do
  let .str pre s := src | none
  let w := s.endsWith "W"
  guard (w || s.endsWith "Within")
  guard (Name.isPrefixOf `OAI.Yamabe (privateToUserName src))
  let i ← env.find? src
  let stem := (s.dropEnd (if w then 1 else 6)).toString
  if i.type.getForallBody.consumeMData.isProp then
    let short := stem ++ m.code
    let long := stem ++ m.long
    let dst ← ([short, long].map (Name.str pre)).find? fun dst =>
      (env.find? dst).any fun j => j.type.getForallBody.consumeMData.isProp
    return ⟨dst, true⟩
  else
    guard (m != .on)
    let dst := Name.str pre stem
    let j ← env.find? dst
    guard ((← j.value?).getUsedConstants.contains src)
    return ⟨dst, false⟩

private def uncap (s : String) : String :=
  (s.take 1).toString.toLower ++ (s.drop 1).toString

private def renamePiece? (old new candidate : String) : Option String :=
  if candidate == old then some new
  else if candidate == old.toLower && old.toUpper == old then
    if new.toUpper == new || new == "Sm" then some new.toLower
    else some (uncap new)
  else if candidate == uncap old then some (uncap new)
  else if candidate == old.toLower then some new.toLower
  else none

/-- Name heuristic. Replace within predicate parent if recognized, plus
underscore-separated W tokens matching constants used in type. -/
private def genName (m : Mode) (src : Name) (type : Expr)
    (custom? : Option Name) : MetaM Name := do
  if src.hasMacroScopes then throwError "aos cannot generate names under macro scopes"
  let .str pre s := src | throwError "invalid aos source {src}"
  let env ← getEnv
  let newPre := match variant? env m pre with
    | some v => v.name
    | none => match variant? env m (privateToUserName pre), pre with
        | some v, .str p _ => .str p v.name.getString!
        | _, _ => pre
  if let some new := custom? then
    if let .str .anonymous s := new then
      return .str newPre s
    throwError "aos override must be a single name component"
  let rules := type.getUsedConstants.filterMap fun n =>
    (variant? env m n).map fun v =>
      renamePiece? n.getString! v.name.getString!
  let s' := String.intercalate "_" <| (s.splitOn "_").map fun seg =>
    (rules.findSome? (· seg)).getD seg
  let dst := Name.str newPre s'
  -- If unchanged, as for function-name-based lemma in O-mode,
  -- append fallback suffix.
  return if dst == src then src.appendAfter ("_" ++ m.code.toLower) else dst

private def isUniv (e : Expr) : Bool :=
  e.consumeMData.isAppOfArity ``Set.univ 1

/-- Cosmetic rewriting for expressions at univ. Assuming conventions.
Rewrites W constants which have univ as argument to their variants, if
any; picks first univ argument. Assumes fixed argument/universe order. -/
private def rewrapUniv (type : Expr) : MetaM Expr :=
  Core.transform type (post := fun e => do
    unless e.isApp do return .done e
    let .const n us := e.getAppFn | return .done e
    let some v := variant? (← getEnv) .a n | return .done e
    let args := e.getAppArgs
    let some i := args.findIdx? isUniv | return .done e
    let newArgs := args[:i].toArray ++ args[i+1:].toArray
    return .done (mkAppN (mkConst v.name us) newArgs))

private def specializeArg? (type : Expr) : MetaM (Option Expr) := do
  let type := type.consumeMData
  if type.isAppOfArity ``Set 1 then
    return some (mkApp (mkConst ``Set.univ type.getAppFn.constLevels!) type.appArg!)
  if type.isAppOfArity ``Membership.mem 5 && isUniv (type.getArg! 3) then
    return some (← mkAppM ``Set.mem_univ #[type.appArg!])
  if type.isAppOfArity ``Set.MapsTo 5 && isUniv type.appArg! then
    return some (← mkAppM ``Set.mapsTo_univ #[type.getArg! 2, type.getArg! 3])
  if type.isApp && type.isAppOf `OAI.Yamabe.Manifolds.UniqueDiffOnLeaves && isUniv type.appArg! then
    let pr ← mkFreshExprMVar type
    let gs ← pr.mvarId!.apply (← mkConstWithFreshMVarLevels `OAI.Yamabe.Manifolds.uniqueDiffOnLeaves_univ)
    unless gs.isEmpty do throwError "aos could not specialize UniqueDiffOnLeaves: {gs}"
    return some (← instantiateMVars pr)
  return none

private structure Result where
  type : Expr
  proof : Expr

/-- Opens lemma arguments, specializing sets as needed. -/
private partial def withArgs (m : Mode) (pr type : Expr) (xs : Array Expr)
    (k : Array Expr → Result → MetaM Result) : MetaM Result := do
  if let .forallE n d b bi := type.consumeMData then
    if m != .on then
      if let some arg ← specializeArg? d then
        return ← withArgs m (mkApp pr arg) (b.instantiate1 arg) xs k
    withLocalDecl n bi d fun x =>
      withArgs m (mkApp pr x) (b.instantiate1 x) (xs.push x) k
  else k xs ⟨type.consumeMData, pr⟩

private structure Generalization where
  point : Expr
  set : Expr
  result : Expr

/-- within predicate to corresponding O or Sm predicate -/
private def genPred (m : Mode) (type : Expr) : MetaM Generalization := do
  let type := type.consumeMData
  let .const n us := type.getAppFn | throwError "expected W predicate, got {type}"
  let some ⟨dst, true⟩ := variant? (← getEnv) m n |
    throwError "could not identify {m.code} variant of W predicate: {type}"
  let args := type.getAppArgs
  if args.size < 2 then throwError "expected trailing set, point: {type}"
  let x := args.back!.consumeMData
  let s := args.pop.back!.consumeMData
  if m == .sm && !isUniv s then throwError "expected univ, got {s}"
  return ⟨x, s, mkAppN (mkConst dst us) (if m == .sm then args.pop.pop else args.pop)⟩

private def membership (xs : Array Expr) (x s hx y t : Expr) : MetaM Expr := do
  if y == x && t == s then return hx
  if isUniv t then return ← mkAppM ``Set.mem_univ #[y]
  for arg in xs do
    let type := (← inferType arg).consumeMData
    if type.isAppOfArity ``Set.MapsTo 5 &&
        (type.getArg! 3).consumeMData == s && type.appArg!.consumeMData == t &&
        (mkApp (type.getArg! 2) x).headBeta == y then
      return mkApp2 arg x hx
  throwError "aos could not infer membership in {t} at {y} (missing MapsTo?)"

private structure GenContext where
  m : Mode
  g : Generalization
  iffConclusion : Bool
  xs : Array Expr
  r : Result
  hx? : Option Expr

/-- Generalize point-dependent hypotheses. Others unchanged. Assumes no
inter-hypothesis dependencies on changing arguments (proof would contain
dangling free variables). -/
private partial def genHyps (ctx : GenContext) (ys : Array Expr)
    (args : Array Expr) : MetaM Result := do
  let {m, g, iffConclusion, xs, r, hx?} := ctx
  if let some arg := xs[args.size]? then
    if arg == g.point then return ← genHyps ctx ys (args.push arg)
    let d ← arg.fvarId!.getDecl
    if !d.type.containsFVar g.point.fvarId! then
      return ← genHyps ctx (ys.push arg) (args.push arg)
    if let some hx := hx? then
      if d.type.consumeMData == (← inferType hx) then
        return ← genHyps ctx ys (args.push hx)
    let h ← genPred m d.type
    -- Check before using the generated binder type; a misidentified
    -- variant (e.g. binder order change) could be ill-typed.
    check h.result
    return ← withLocalDecl d.userName d.binderInfo h.result fun hyp => do
      let app := mkApp hyp h.point
      let app ← if let some hx := hx? then
        pure <| mkApp app (← membership xs g.point g.set hx h.point h.set)
      else pure app
      genHyps ctx (ys.push hyp) (args.push app)
  else
    let type ← mkForallFVars ys g.result
    let pointProof := r.proof.replaceFVars xs args
    let fn ← mkLambdaFVars (#[g.point] ++ hx?.toArray) pointProof
    let body ← if iffConclusion then do
        check fn
        mkAppM (if hx?.isSome then ``forall₂_congr else ``forall_congr') #[fn]
      else pure fn
    return ⟨type, ← mkLambdaFVars ys body⟩

private def generalizeLemma (m : Mode) (xs : Array Expr) (r : Result) : MetaM Result := do
  let iffConclusion := r.type.isAppOfArity ``Iff 2
  let g ← if iffConclusion then do
      let l ← genPred m (r.type.getArg! 0)
      let r ← genPred m (r.type.getArg! 1)
      unless l.point == r.point && l.set == r.set do
        throwError "both predicates in iff must have same point and set"
      pure { l with result := mkApp2 (mkConst ``Iff) l.result r.result }
    else genPred m r.type
  unless xs.contains g.point do throwError "expected point variable, got {g.point}"
  let k hx? := genHyps {m, g, iffConclusion, xs, r, hx?} #[] #[]
  if m == .on then
    withLocalDeclD `hx (← mkAppM ``Membership.mem #[g.set, g.point]) (fun hx => k (some hx))
  else k none

private def variantProof (m : Mode) (pr : Expr) : MetaM Expr := do
  let ⟨t, p⟩ ← withArgs m pr (← inferType pr) #[] fun xs r => do
    if m == .a then
      return ⟨← mkForallFVars xs r.type, ← mkLambdaFVars xs r.proof⟩
    generalizeLemma m xs r
  let t ← if m == .on then pure t else rewrapUniv t
  if t.hasFVar || p.hasFVar then
    throwError "dangling variables: unsupported dependency on point or hypothesis"

  let p := mkExpectedPropHint p t
  check p
  return p

syntax aosMode := ident (" := " ident)?
syntax (name := aos) &"aos" (ppSpace aosMode)* : attr

initialize
  registerBuiltinAttribute {
    name := `aos
    descr := "generate at/on/global variants of lemma"
    applicationTime := .afterCompilation
    add := fun src stx kind => MetaM.run' do
      let `(attr| aos $args*) := stx | throwUnsupportedSyntax
      unless kind == AttributeKind.global do throwError "aos must be a global attribute"
      let variants ← if args.isEmpty then
          pure (Mode.all.map (·, none))
        else args.mapM fun arg => do
          let `(aosMode| $code $[:= $id]?) := arg | throwUnsupportedSyntax
          let some m := Mode.all.find? (fun m =>
              Name.mkSimple m.code == code.getId.eraseMacroScopes)
            | throwError "expected aos variant (A / O / Sm)"
          return (m, id.map fun i => i.getId.eraseMacroScopes)
      for (m, custom?) in variants do
        let dst ← genName m src (← getConstInfo src).type custom?
        addRelatedDecl src dst stx (← `(optAttrArg| ))
          (docstringPrefix? := some s!"{m.code} variant of `{src}`.") fun pr levels => do
            return (← variantProof m pr, levels)
  }

end Yamabe.Manifolds.SmoothVariants

end

end OAI
