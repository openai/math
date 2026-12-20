module
public meta import OAI.NumberTheory.RankCircuits.XTrop.Scalar

/-! As Trop.Parse; optional Cash lifting and triggers. -/

public meta section
namespace OAI.NumberTheory.RankCircuits.Tropic.X.Scan
open Lean Meta

private def iffLink (e : Expr) (l : Lit) (proof : Expr) : M Lit := input do
  let a ← Input.atom e
  Input.iffRule a l proof
  return a

private def ask (x : Var) (pos neg : Bool) (gap : Option Expr := none) : M Unit :=
  labels (·.ask x ⟨pos,neg,gap⟩)

private def eqLit (e : Expr) (x y : Var) : M Lit := do
  let z ← dag Dag.zero
  if y.idx == z.idx then
    ask x true true
    return x.zero
  if x.idx == z.idx then
    ask y true true
    return ← iffLink e y.zero (mkApp (← fn ``Op.eqZero) y.e)
  let d ← dag (Dag.diff x y)
  ask d true true
  iffLink e d.zero (mkApp2 (← fn ``Op.eqSub) x.e y.e)

private def leLit (e : Expr) (x y : Var) : M Lit := do
  let z ← dag Dag.zero
  if y.idx == z.idx then
    ask x true false
    return x.np
  if x.idx == z.idx then
    ask y false true
    return y.nn
  let d ← dag (Dag.diff x y)
  ask d true false
  iffLink e d.np (mkApp2 (← fn ``Op.leSub) x.e y.e)

private def ordLit (e : Expr) (strict : Bool) (x y : Var) : M Lit := do
  if !strict then return ← leLit e x y
  let l ← leLit (mkApp2 (← fn ``Op.le) y.e x.e) y x
  iffLink e l.flip (mkApp2 (← fn ``Op.ltNot) x.e y.e)

private def parseScale (g : Expr) : M Scale := do
  -- Avoid a cost variable for the default scale 2.
  if g.isAppOfArity ``OfNat.ofNat 3 && (g.getArg! 1).rawNatLit? == some 2 then
    if ← checkEq g (mkApp (← fn ``Op.natural) (mkRawNatLit 0)) then
      pend g
      return (← get).dag.p.unitScale
  input (Input.scaleFor (← parseK g))

private inductive Via
  | eq | weak | strict

private def liftComparison (e : Expr) (a : Adapter) (x y : Expr) (how : Via) : M Lit := do
  let xx ← parseK (mkApp a.send x)
  let yy ← parseK (mkApp a.send y)
  let d ← dag (Dag.diff xx yy)
  let f := (← read).f
  let mk n := mkApp2 (a.ap f n) x y
  let both := if let .eq := how then true else false
  let gap := if a.discrete then some (mkApp (mk ``Map.gap) Cash.rflTrue) else none
  ask d true both gap
  match how with
  | .eq => iffLink e d.zero (mk ``Map.eq)
  | .weak => iffLink e d.np (mk ``Map.weak)
  | .strict => iffLink e d.np.flip (mk ``Map.strict)

private def propBin (e p q : Expr) (a b : Lit) (kind : Parse.Form) : Input.M Lit := do
  let c ← Input.atom e
  let rule n := mkApp2 (mkConst n) p q
  match kind with
  | .and .. =>
    Input.fact #[c] a (rule ``And.left)
    Input.fact #[c] b (rule ``And.right)
    Input.fact #[a,b] c (rule ``And.intro)
    Input.choice c.flip #[a.flip,b.flip]
  | .or .. =>
    Input.fact #[a] c (rule ``Or.inl)
    Input.fact #[b] c (rule ``Or.inr)
    Input.fact #[c,a.flip] b (rule ``Op.orElim)
    Input.choice c #[a,b]
  | .imp .. =>
    Input.fact #[a.flip] c (rule ``Op.impLeft)
    Input.fact #[b] c (rule ``Op.impRight)
    Input.fact #[c,a] b (rule ``Op.impApp)
    Input.choice c #[a.flip,b]
  | _ => -- iff
    Input.fact #[c,a] b (rule ``Iff.mp)
    Input.fact #[c,b] a (rule ``Iff.mpr)
    Input.fact #[a,b] c (rule ``Op.iffPos)
    Input.fact #[a.flip,b.flip] c (rule ``Op.iffNeg)
    Input.choice c #[a,a.flip]
    Input.choice c.flip #[a,a.flip]
  return c

private def parseForm (recP : Expr → M Lit) (e : Expr) : M Lit := do
  let atomic : M Lit := do
    let key ← canonical e true
    if let some l := (← get).parsed[key]? then return l
    input (Input.atom e)
  let kind ← form e
  match kind with
  | .tt =>
    let l ← atomic
    input <| Input.unit l (mkConst ``True.intro)
    return l
  | .ff =>
    let l ← atomic
    input <| Input.unit l.flip (lam #[mkConst ``False] (mkBVar 0))
    return l
  | .un p =>
    let a ← recP p
    iffLink e a.flip (mkApp (mkConst ``Iff.refl) e)
  | .and p q | .or p q | .imp p q | .iff p q =>
    input <| propBin e p q (← recP p) (← recP q) kind
  | .eq k x y =>
    if ← checkK k then eqLit e (← parseK x) (← parseK y)
    else if let some a ← adapter k then liftComparison e a x y .eq
    else atomic
  | .order k strict flip op x y =>
    if ← checkK k then
      unless ← binaryOK e op do return ← atomic
      let x ← parseK x
      let y ← parseK y
      if flip then ordLit e strict y x else ordLit e strict x y
    else
      let some a ← adapter k | atomic
      let n := if strict then (if flip then ``Map.gt else ``Map.lt)
               else if flip then ``Map.ge else ``Map.le
      unless ← checkEq e.appFn!.appFn! (a.ap (← read).f n) do return ← atomic
      let (x,y) := if flip then (y,x) else (x,y)
      if strict then liftComparison e a y x .strict
      else liftComparison e a x y .weak
  | .cmp k g x y =>
    unless ← checkK k do return ← atomic
    if ← checkEq e.appFn!.appFn!.appFn! (← fn ``Op.cmp) then
      input <| Input.inputCmp (← parseScale g) (← parseK x) (← parseK y)
    else atomic
  | .atom => atomic

private partial def parseP (e : Expr) : M Lit := do
  if let some l := (← get).parsed[e]? then return l
  withIncRecDepth do
    Lean.Core.checkSystem "xtrop"
    pend e
    let l ← if let some e' ← step? (← read).flags e then parseP e'
      else if let some r ← (← read).hook.prop (← depthConfig) e then do
        let l ← iffLink e (← parseP r.rhs) r.iffProof
        modify fun s => { s with parsed := s.parsed.insert e l }
        for (p,h) in r.facts do
          input <| Input.unit (← parseP p) h
        pure l
      else parseForm parseP e
    modify fun s => { s with parsed := s.parsed.insert e l }
    return l

private def addFact (p h : Expr) : M Unit := do
  input <| Input.unit (← parseP p) h

-- The instantiated pattern is defeq but may parse differently
-- from the trigger (atom canonicalization isn't complete).
-- Include equality (or iff) in case the difference matters.
private def bridge (e pat : Expr) : M Unit := do
  if e != pat then
    if ← isProp e then
      addFact (mkApp2 (mkConst ``Iff) e pat) (mkApp (mkConst ``Iff.refl) e)
    else addFact (← mkEq e pat) (← mkEqRefl e)

private def poll : Pending → M Unit
  | .trigger e f ns => do
    for n in ns do
      if let some (h,pat) ← trigger? e f n then
        let p ← instantiateMVars (← inferType h)
        if !p.hasExprMVar then
          addFact p h
          bridge e pat
  | .rule e rules => do
    for r in rules do
      if let some a ← r.apply? (← read).base e then
        addFact a.type a.pf
        -- No bridge: trigger position after substitution may move
        -- in pathological cases; typically canonicalization suffices here.

private def hint (x : Expr) : M Var := do
  let k ← instantiateMVars (← inferType x)
  if ← checkK k then return ← parseK x
  let some a ← adapter k
    | throwError "xtrop: unsupported type for hint {x} (field {(← read).f.type})"
  parseK (mkApp a.send x)

private def process (goal goalNeg : Expr) (facts : Array (Expr × Expr))
    (hints : Array Expr) : M (Sheet × Ks) := do
  input <| Input.unit (← parseP goal).flip goalNeg
  for (p,h) in facts do addFact p h
  let hs : Ks ← hints.foldlM (fun s x => return s.insert (← hint x).idx) {}
  let c ← read
  for _ in [:c.flags.maxRounds] do
    let todo ← modifyGet fun s => (s.pending,{s with pending := #[]})
    if todo.isEmpty then break
    for task in todo do poll task
  for (p,h) in (← NatChain.facts (← get).chain) do addFact p h
  let s ← get
  return (← Label.finish s.dag c.setup s.labels c.flags.integers s.extra,hs)

def run (ctx : Context) (goal goalNeg : Expr) (facts : Array (Expr × Expr))
    (hints : Array Expr) : MetaM (Sheet × Ks) :=
  let dag := Dag.init ctx.f (min ctx.flags.powLimit 1024)
  ((process goal goalNeg facts hints ctx).run' { dag }).run' {}

end OAI.NumberTheory.RankCircuits.Tropic.X.Scan
