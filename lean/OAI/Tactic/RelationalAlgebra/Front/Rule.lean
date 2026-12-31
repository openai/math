module

public import OAI.Tactic.RelationalAlgebra.Front.Predicate

public section

namespace OAI.Tactic.RelationalAlgebra.Front

open SIMD

/-!
# Guarded challenge rule wrappers
-/

theorem transferFact (α : Type) [Codec α] (f : α → Prop)
    (x : α) (k) (e : k = Codec.encode x) (h : f x) :
    f (Codec.decode k) := by
  rwa [e, Codec.decode_encode]

/-- Pack an existential rule even when conditional on a proposition `g`. -/
theorem useWitness (α : Type) [Codec α] (f : α → Prop) (g : Prop)
    (h : g → ∃ w, f w) (facts : BitVec (Codec.width α) → Prop)
    (k : ∀ b, (g → f (Codec.decode b)) → facts b) :
    ∃ b, facts b := by
  by_cases hg : g
  · obtain ⟨w,hw⟩ := h hg
    exact ⟨_, k (Codec.encode w) (fun _ => by simpa)⟩
  · exact ⟨_, k 0 (fun hg' => (hg hg').elim)⟩

meta section
open Lean Meta

/-- Accumulated hypotheses inside rule body, and how to derive the
current subformula from them (and proof of ambient guard). -/
private structure Path where
  condition : Option Expr := none
  proof : Expr → Expr → Expr

private def Path.proj (p : Path) (idx : Nat) : Path :=
  { p with proof := fun h k => mkProj ``And idx (p.proof h k) }

private def Path.under (p : Path) (hyp : Expr) : Path :=
  if let some c := p.condition then
    ⟨some (mkAnd c hyp), fun h k =>
      mkApp (p.proof h (mkProj ``And 0 k)) (mkProj ``And 1 k)⟩
  else ⟨some hyp, fun h k => mkApp (p.proof h (mkConst ``True.intro)) k⟩

private structure Fact where
  type : Expr
  proof : Expr
  code : String
deriving Inhabited

private structure RuleContext extends Compile where
  predicates : Array Predicate
  root : Predicate
  key : Expr
  g : Expr

def atom? (predicates : Array Predicate) (e : Expr) :
    MetaM (Option (Predicate × Array Expr)) := do
  let some (pat,args) := pattern? e | return none
  let candidates := predicates.filter (·.pattern == pat)
  let accept := fun (p : Predicate) => some (p,args.drop (args.size - p.tuple.arity))
  if candidates.size ≤ 1 then return candidates[0]?.bind accept
  -- Overloaded head: compare prefix arguments. Only consider prefixes
  -- without loose variables (for the predicate premise we are looking
  -- under binders). Prefer syntactic match. This is just for choosing the
  -- intended instantiation; as usual the kernel checks proof terms.
  let test (p : Predicate) (defEq : Bool) : MetaM Bool := do
    let some (_,xs) := pattern? p.orig | unreachable!
    for x in xs, y in args do
      if x == y then continue
      if !defEq || y.hasLooseBVars || !(← isDefEq x y) then return false
    return true
  for defEq in [false,true] do
    for p in candidates do
      if ← test p defEq then return accept p
  throwError "no overload for predicate {pat.head}"

private def isDecrease (c : RuleContext) (p : Predicate) (e : Expr) : Bool :=
  if let some (target,_) := p.measure? then
    if let some (root,_) := c.root.measure? then
      match_expr e with
      | LT.lt _ _ a b =>
        (pattern? a).any (·.1 == target) && (pattern? b).any (·.1 == root)
      | _ => false
    else false
  else false

private def guardFact (c : RuleContext) (path : Path) (t : Expr)
    (prove : Expr → Expr) (code : String) : MetaM Fact := do
  let cond ← c.toCompile.prop (path.condition.getD (mkConst ``True))
  let type ← mkArrowN #[c.g, cond.holds] t
  let proof ← withLocalDeclD `h c.g fun h =>
    withLocalDeclD `hc cond.holds fun hc =>
      mkLambdaFVars #[h,hc] (prove (path.proof h (cond.orig hc)))
  return { type, proof, code := s!"{← c.serialize cond.scalar} {code}" }

private def makeAtom (c : RuleContext) (path : Path) (p : Predicate)
    (args : Array Expr) (decreases : Bool) : MetaM Fact := do
  let x := p.tuple.pack args
  let (k,e) ← c.reify x
  let fact (P μ : Expr) :=
    if decreases then
      mkAnd (mkApp2 (mkConst ``Nat.lt) μ (mkApp c.root.mu c.key)) P
    else P
  let t := fact (mkApp p.packed k) (mkApp p.mu k)
  let f ← withLocalDeclD `y p.tuple.type fun y =>
    mkLambdaFVars #[y] (fact (p.predTuple y) (p.muTuple y))
  let prove := mkApp7 (mkConst ``transferFact) p.tuple.type p.tuple.codec f x k e
  guardFact c path t prove
    s!"{if decreases then "dec" else "atom"} {asText p.name} {← c.serialize k}"

/-- Flatten conjunctions / implications. -/
private partial def makeFacts (c : RuleContext) (path : Path) (e : Expr) :
    MetaM (Array Fact) := do
  let e := e.consumeMData
  if let .letE _ _ v b _ := e then
    return ← makeFacts c path (b.instantiate1 v)
  if let .forallE _ a b _ := e then
    if b.hasLooseBVars then throwError "expected implication, found {e}"
    return ← makeFacts c (path.under a) b
  let_expr And a b := e | do
    if let some (p,xs) ← atom? c.predicates e then
      return #[← makeAtom c path p xs false]
    let r ← c.toCompile.prop e
    return #[← guardFact c path r.holds r.enc s!"scalar {← c.serialize r.scalar}"]
  if let some (p,xs) ← atom? c.predicates b then
    if isDecrease c p a then return #[← makeAtom c path p xs true]
  let left ← makeFacts c (path.proj 0) a
  return left ++ (← makeFacts c (path.proj 1) b)

/-- Parse existentials, to body with loose variables. -/
private partial def parseExists (e : Expr) (ds : Array Data := #[]) :
    MetaM (Array Data × Expr) := do
  let_expr Exists ty pred := e.consumeMData | return (ds,e)
  if ty.hasLooseBVars then throwError "dependent witness type"
  let rest := (mkApp (pred.liftLooseBVars 0 1) (mkBVar 0)).headBeta
  parseExists rest (ds.push (← mkData ty))

/-- Pack witnesses into tuple. -/
private partial def packExists (t : Tuple) (f : Expr) (e h : Expr)
    (xs : Array Expr := #[]) : MetaM Expr := do
  if xs.size == t.arity then
    return mkApp4 (mkConst ``Exists.intro [1]) t.type f (t.pack xs) h
  let_expr Exists ty pred := e.consumeMData | throwError "expected witness"
  let k ← withLocalDeclD `x ty fun x => do
    let rest := (mkApp pred x).headBeta
    withLocalDeclD `hx rest fun hx => do
      let proof ← packExists t f rest hx (xs.push x)
      mkLambdaFVars #[x,hx] proof
  let target := mkApp2 (mkConst ``Exists [1]) t.type f
  return mkApp5 (mkConst ``Exists.elim [1]) ty pred target h k

def makeRule (c : Context) (ps : Array Predicate) (name : Name)
    (rule : Expr) : MetaM Unit := do
  let (ds,stmt) ← forallData (← inferType rule)
  let .forallE _ source _ _ := stmt.consumeMData
    | throwError "rule missing predicate premise"
  let some (root,_) ← atom? ps source | throwError "unknown source predicate"
  if ds.size < root.tuple.arity then throwError "rule missing keys"
  let params ← mkTuple (ds.drop root.tuple.arity)
  withLocalDeclD `key root.tuple.BV fun key =>
   withLocalDeclD `play params.BV fun play => do
     let args := root.tuple.fromBV key ++ params.fromBV play
     let .forallE _ _ target _ := (stmt.instantiateRev args).consumeMData | unreachable!
     if target.hasLooseBVars then throwError "dependent premise"
     let (witnesses,body) ← parseExists target
     let t ← mkTuple witnesses
     let f ← withLocalDeclD `y t.type fun y =>
       mkLambdaFVars #[y] (body.instantiateRev (t.unpack y))
     let g := mkApp root.packed key
     let existsProof ← withLocalDeclD `hg g fun hg => do
       let raw := mkApp (mkAppN rule args) hg
       mkLambdaFVars #[hg] (← packExists t f target raw)
     let fn := mkApp5 (mkConst ``useWitness) t.type t.codec f g existsProof
     withLocalDeclD `w t.BV fun w => do
       let e := body.instantiateRev (t.fromBV w)
       withLocalDeclD `hw (← mkArrow g e) fun hw => do
         let rc : RuleContext := {
           toCompile := ← c.mkCompile #[key,play,w]
           predicates := ps, root, key, g }
         let facts ← makeFacts rc { proof := fun hg _ => mkApp hw hg } e
         let paramsText := s!"{asText name} {asText root.name} {params.w} {t.w}"
         c.out.write s!"rule {paramsText} {facts.size}"
         for fact in facts do c.out.write fact.code
         c.out.modify fun m => {m with rules := m.rules.push name}
         let (cond,pf) := facts.foldr (fun fact (ty,pf) =>
           (mkAnd fact.type ty, mkApp4 (mkConst ``And.intro) fact.type ty fact.proof pf))
           (mkConst ``True,mkConst ``True.intro)
         let cond ← mkLambdaFVars #[w] cond
         let k ← mkLambdaFVars #[w,hw] pf
         c.addDecl (`rule ++ name) true
           (← mkForallFVars #[key,play] (mkApp2 (mkConst ``Exists [1]) t.BV cond))
           (← mkLambdaFVars #[key,play] (mkApp2 fn cond k))
