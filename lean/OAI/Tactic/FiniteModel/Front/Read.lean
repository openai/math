module

public meta import Lean.Meta.WHNF
public import OAI.Tactic.FiniteModel.Front.Rigid

/-!
# Reading finite-model rules

`withHigh` reads a structure of rules and an optional query into the clause language
described in `Front.IR`. Each clause carries a proof relating it to the original rule.
-/

meta section
namespace OAI.Tactic.FiniteModel.Front
open Lean Meta

/-! ## Clausification

Normalize formulas to disjunctions of literals, allowing guards and finite loops.
Introduce auxiliary symbols and their defining equations as needed.
-/

inductive Form where
  | leaf (e : Expr)
  | atom (id : Nat) (args : Array Expr)
  | gate (a : Expr)
  | not (a : Expr)
  | and (a b : Expr)
  | or (a b : Expr)
  | imp (a b : Expr)
  | iff (a b : Expr)
  | ite (p dec a b : Expr)
  | quant (all : Bool) (type : Expr) (bounds : Option Bounds) (f : Expr)
deriving Inhabited

private def stop : List Name := [
  ``True,``False,``Eq,``Ne,``LT.lt,``GT.gt,``LE.le,``GE.ge,
  ``Gate,``Not,``And,``Or,``Iff,``ite,``Exists,``AllRange,``ExRange,
  ``Stage.All,``Stage.Rigid,``Stage.Want,``Stage.In,``Stage.Check
]

def expose (e : Expr) : M Expr := do
  let proj := (← get).proj
  whnfHeadPred e fun u =>
    let n := u.getAppFn.constName
    return !(stop.contains n || proj.contains n)

def Ctx.openTerm (c : Ctx) (e : Expr) : Bool :=
  e.containsFVar c.x.fvarId! || e.containsFVar c.i.fvarId!

def checkPure (c : Ctx) (e : Expr) : MetaM Unit := do
  if c.openTerm e then
    throwError "expected a pure term (may not mention the structure or slot) at {e}"

def bv (w : Expr) : Expr := mkApp (mkConst ``BitVec) w

def view (c : Ctx) (e : Expr) : M Form := do
  let u ← expose e
  if let .forallE n a b _ := u then
    if ← isProp a then
      if b.hasLooseBVars then
        throwError "proof-dependent implication at {u}"
      return .imp a b
    return .quant true a none (lam n a b)
  match_expr u with
  | Gate a => return .gate a
  | Not a => return .not a
  | And a b => return .and a b
  | Or a b => return .or a b
  | Iff a b => return .iff a b
  | ite _ p d a b =>
    checkPure c p
    return .ite p d a b
  | Exists ty f => return .quant false ty none f
  | AllRange w lo hi f =>
    checkPure c lo; checkPure c hi
    return .quant true (bv w) (some (lo,hi)) f
  | ExRange w lo hi f =>
    checkPure c lo; checkPure c hi
    return .quant false (bv w) (some (lo,hi)) f
  | _ =>
    let st ← get
    if let some id := st.proj.find? u.getAppFn.constName then
      -- s, x, i, args...
      let args := u.getAppArgs.extract 3 u.getAppNumArgs
      for a in args do checkPure c a
      let l : Lit := ⟨id,false,args⟩
      unless ← isDefEq u (l.expr st.syms) do
        throwError "expected atom on the structure at the current slot at {u}"
      return .atom id args
    else if c.openTerm e then
      checkPure c u
      return .leaf u
    else return .leaf e

/-- Pure subtree? Used to recognize guards. Conservatively requires no slot
occurrence and no quantifier (at connective positions). -/
partial def pureQ (c : Ctx) (e : Expr) : M Bool := do
  if c.openTerm e then return false
  if let some r := (← get).pureCache[e]? then return r
  let r ← match ← view c e with
    | .leaf .. => pure true
    | .atom .. | .gate .. | .quant .. => pure false
    | .not a => pureQ c a
    | .and a b | .or a b | .imp a b | .iff a b | .ite _ _ a b =>
      pureQ c a <&&> pureQ c b
  modify fun st => { st with pureCache := st.pureCache.insert e r }
  return r

/-- Canonical polarity for a gate. Flattening is possible in that polarity
at outer level. Not used for atom/gate/not. -/
def Form.polarity : Form → Bool
  | .and .. | .iff .. => true
  | .quant all .. => all
  | _ => false

/-- Result of normalization, including equivalence `nf ↔ signed e neg`.
Here `nf` is the high semantics of the result (cached at construction). -/
structure Norm (α : Type) where
  val   : α
  nf    : Expr
  proof : Expr
deriving Inhabited

def dbl {α : Type} (a : Expr) (neg : Bool) (r : Norm α) : Norm α :=
  if !neg then r
  else { r with proof := pf ``Pf.dbl #[a,r.nf,r.proof] }

def normLit (id : Nat) (args : Array Expr) (e : Expr) (neg : Bool) : Norm Lit :=
  let g := signed e neg
  ⟨⟨id,neg,args⟩,g,pf ``Iff.refl #[g]⟩

def Norm.lit (r : Norm Lit) : Norm D :=
  ⟨.lit r.val,r.nf,r.proof⟩

def normPure (e : Expr) (neg : Bool) : Norm D :=
  let g := signed e neg
  ⟨.guard g (.lit one),mkAnd g top,pf ``Pf.pureLeaf #[g]⟩

def normOr (thm : Name) (a b : Expr) (x y : Norm D) : Norm D :=
  ⟨.or x.val y.val,mkOr x.nf y.nf,pf thm #[a,b,x.nf,y.nf,x.proof,y.proof]⟩

def normGuard (thm : Name) (a b g : Expr) (x : Norm D) : Norm D :=
  ⟨.guard g x.val,mkAnd g x.nf,pf thm #[a,b,x.nf,x.proof]⟩

def normIte (p dec a b : Expr) (neg : Bool) (x y : Norm D) : Norm D :=
  ⟨.or (.guard p x.val) (.guard (mkNot p) y.val),
   mkOr (mkAnd p x.nf) (mkAnd (mkNot p) y.nf),
   pf (if neg then ``Pf.mite else ``Pf.pite) #[a,b,x.nf,y.nf,p,dec,x.proof,y.proof]⟩

def normQuant (p : Param) (all : Bool) (bounds : Option Bounds)
    (f : Expr) (x : Norm D) : Norm D :=
  let u := p.bind x.nf
  let h := p.bind x.proof
  let proof := if let some (lo,hi) := bounds then
    pf (if all then ``Pf.mallr else ``Pf.pexr) #[mkRawNatLit p.w,lo,hi,f,u,h]
  else
    pf (if all then ``Pf.mall else ``Pf.pex) #[p.d.type,f,u,h]
  ⟨.loop p bounds x.val,loopExpr p bounds x.nf,proof⟩

def addGate (c : Ctx) (ps : Array Param) (key e : Expr) (neg : Bool) (x : Norm D) : M Nat := do
  let (g,h) ← rigidGate c (← get).syms e neg x.val x.proof
  let proof := pf ``Pf.gate #[c.s,c.bind (signed e neg),c.bind x.nf,c.bind x.proof]
  modifyGet fun st =>
    let id := st.syms.size
    let s : Sym := ⟨none,ps,e,g,h,some st.rules.size⟩
    let r : Rule := ⟨none,ps,top,none,false,some ⟨id,neg,vals ps⟩,x.val,proof⟩
    (id,{ st with syms := st.syms.push s, rules := st.rules.push r, gates := st.gates.insert key id })

def imp (a b : Expr) : Expr := mkForall .anonymous .default a b

/-- Recognize an already literal-shaped formula (also allowing `Gate` wrappers). -/
partial def litView? (c : Ctx) (e : Expr) (neg := false) : M (Option (Norm Lit)) := do
  match ← view c e with
  | .atom id args => return normLit id args e neg
  | .gate a => litView? c a neg
  | .not a => return (← litView? c a (!neg)).map (dbl a neg)
  | _ => return none

mutual
  /-- Produce a literal, introducing a gate if necessary. The cache allows
  reusing gates for formulas differing by a renaming of their parameters. -/
  partial def asLit (c : Ctx) (ps : Array Param) (e : Expr) (neg : Bool) : M (Norm Lit) := do
    match ← view c e with
    | .atom id args => return normLit id args e neg
    | .gate a => asLit c ps a neg
    | .not a => return dbl a neg (← asLit c ps a (!neg))
    | f =>
      let ps := ps.filter fun p => e.containsFVar p.d.fvarId
      let key := paramsFn ps e
      let id ← if let some id := (← get).gates[key]? then
        pure id
      else do
        let side := f.polarity
        addGate c ps key e side (← asD c ps e side false)
      return normLit id (vals ps) e neg

  /-- Produce a disjunction, flattening where possible. -/
  partial def asD (c : Ctx) (ps : Array Param) (e : Expr) (neg inner : Bool) : M (Norm D) := do
    if ← pureQ c e then return normPure e neg
    match ← view c e with
    | .leaf a => return normPure a neg
    | .atom id args => return (normLit id args e neg).lit
    | .gate a => return (← asLit c ps a neg).lit
    | .not a => return dbl a neg (← asD c ps a (!neg) inner)
    | .and a b =>
      if neg then
        return normOr ``Pf.mand a b (← asD c ps a true inner) (← asD c ps b true inner)
      if ← pureQ c a then
        return normGuard ``Pf.gand a b a (← asD c ps b false inner)
      return (← asLit c ps e neg).lit
    | .or a b =>
      if !neg then
        return normOr ``Pf.por a b (← asD c ps a false inner) (← asD c ps b false inner)
      if ← pureQ c a then
        return normGuard ``Pf.gor a b (mkNot a) (← asD c ps b true inner)
      return (← asLit c ps e neg).lit
    | .imp a b =>
      if !neg then
        return normOr ``Pf.pimp a b (← asD c ps a true inner) (← asD c ps b false inner)
      if ← pureQ c a then
        return normGuard ``Pf.gimp a b a (← asD c ps b true inner)
      return (← asLit c ps e neg).lit
    | .iff a b =>
      if !neg then return (← asLit c ps e neg).lit
      return normOr ``Pf.miff a b
        (← asD c ps (imp a b) true inner) (← asD c ps (imp b a) true inner)
    | .ite p dec a b =>
      return normIte p dec a b neg (← asD c ps a neg inner) (← asD c ps b neg inner)
    | .quant all ty bounds f =>
      if neg != all || inner then return (← asLit c ps e neg).lit
      let n := if f.isLambda then f.bindingName! else `t
      withLocalDeclD n ty fun x => do
        let p ← paramOf x
        let y ← asD c (ps.push p) (f.beta #[x]) neg true
        return normQuant p all bounds f y
end

/-! ## Reading declarations -/

inductive Conclusion where
  | rigid (p : Expr)
  | all (p : Expr)
  | want (a b : Expr)
deriving Inhabited

structure Premises where
  params : Array Param := #[]
  guard : Expr := top
  range : Option Bounds := none
  apply : Expr → Option Expr → Expr
deriving Inhabited

structure Field extends Premises where
  name : Name
  conc : Conclusion
deriving Inhabited

partial def field (name : Name) (type : Expr) (ps : Premises) : M Field := do
  let e ← expose type
  match_expr e with
  | Stage.All _ p => return ⟨ps,name,.all p⟩
  | Stage.Want _ a b => return ⟨ps,name,.want a b⟩
  | Stage.Rigid _ p =>
    if ps.range.isSome then throwError "rigidity cannot depend on ix"
    return ⟨ps,name,.rigid p⟩
  | _ =>
    let .forallE n a b _ := e | throwError "expected a rule, got {e}"
    if ← isProp a then
      if b.hasLooseBVars then throwError "rule may not depend on proof of {a}"
      match_expr (← expose a) with
      | Stage.In _ lo hi =>
        if ps.range.isSome then throwError "repeated ix range"
        field name b { ps with
          range := some (lo,hi)
          apply := fun g h => mkApp (ps.apply g none) h.get! }
      | _ =>
        let both := both ps.guard a
        field name b { ps with
          guard := both.prop
          apply := fun g h => mkApp (ps.apply (both.left g) h) (both.right g) }
    else
      withLocalDeclD n a fun x => do
        field name (b.instantiate1 x) { ps with
          params := ps.params.push (← paramOf x)
          apply := fun g h => mkApp (ps.apply g h) x }

def withField {α : Type} (f : Field) (k : M α) : M α :=
  withExistingLocalDecls (f.params.toList.map (·.d)) k

def setRigid (c : Ctx) (f : Field) (p : Expr) : M Nat := withField f do
  let .atom id args ← view c (p.beta #[c.i])
    | throwError "expected atomic rigidity body at {p}"
  let ys := vals f.params
  unless args.size == ys.size do throwError "rigidity parameter count mismatch"
  for a in args, y in ys do
    unless ← isDefEq a y do throwError "expected {y} instead of {a} in rigidity rule"
  checkPure c f.guard
  let s := (← get).syms[id]!
  let xs := vals s.params
  let rigid := f.guard.replaceFVars ys xs
  let h ← hyps c.s f.guard none fun g _ => pure (f.apply g none)
  modify fun st => { st with syms := st.syms.set! id { s with rigid, proof := h.replaceFVars ys xs } }
  return id

def addRule (f : Field) (want : Bool) (head : Option Lit) (body : D) (proof : Expr) : M Unit :=
  modify fun st => { st with
    rules := st.rules.push ⟨some f.name,f.params,f.guard,f.range,want,head,body,proof⟩ }

def proveRule (c : Ctx) (f : Field) (thm : Name) (args : Array Expr) : MetaM Expr :=
  hyps c.s f.guard f.range fun g h =>
    pure <| pf thm (args.push (f.apply g h))

def processField (c : Ctx) (f : Field) : M Unit := withField f do
  match f.conc with
  | .rigid .. => pure ()
  | .all p =>
    let e := p.beta #[c.i]
    if let .iff a b ← view c e then
      if let some x ← litView? c a then
        let y ← asD c f.params b false false
        let h ← proveRule c f ``Pf.fork #[c.s,c.bind a,c.bind b,c.bind x.nf,c.bind y.nf,
          c.bind x.proof,c.bind y.proof]
        addRule f false (some x.val) y.val h
        return
    let y ← asD c f.params e false false
    let h ← proveRule c f ``Pf.trunk #[c.s,p,c.bind y.nf,c.bind y.proof]
    addRule f false none y.val h
  | .want a b =>
    let x ← asLit c f.params (a.beta #[c.i]) true
    let y ← asLit c f.params (b.beta #[c.i]) false
    let h ← proveRule c f ``Pf.want #[c.s,a,b,c.bind x.nf,c.bind y.nf,c.bind x.proof,c.bind y.proof]
    addRule f true none (.or x.lit.val y.lit.val) h

def registerSym (c : Ctx) (proj : Name) (x : Expr) : M Unit := do
  let fn := pf proj #[c.s,x,c.i]
  forallTelescopeReducing (← inferType fn) fun xs ty => do
    unless ← isDefEq ty (.sort .zero) do throwError "predicate expected at {proj}"
    let a := mkAppN fn xs
    let ps ← xs.mapM fun a => do paramOf a
    let s : Sym := ⟨some proj,ps,a,bot,impossible c a,none⟩
    modify fun st => { st with syms := st.syms.push s, proj := st.proj.insert proj st.syms.size }

def readField (c : Ctx) (x hx : Expr) (proj : Name) : M Field := do
  let a := pf proj #[c.s,x,hx]
  field proj (← inferType a) { apply := fun _ _ => a }

def runLevel (c : Ctx) (x hx : Expr) (syms fields : Array Name) : M Unit := do
  -- Deliberately scope auxiliary names to each ruleset.
  modify fun st => { st with gates := {}, pureCache := {} }
  let start := (← get).syms.size
  for proj in syms do registerSym c proj x
  let fs ← fields.mapM (readField c x hx)
  let mut rigid := #[]
  for f in fs do
    if let .rigid p := f.conc then
      let id ← setRigid c f p
      if id < start || rigid.contains id then
        throwError "invalid or repeated rigidity rule {f.name}"
      rigid := rigid.push id
  for f in fs do
    try processField c f
    catch e => throwError "at {f.name}: {e.toMessageData}"

def fieldsOf (x : Expr) : MetaM (Array Name) := do
  let ty ← whnf (← inferType x)
  let name := ty.getAppFn.constName
  let some info := getStructureInfo? (← getEnv) name
    | throwError "expected structure, got {ty}"
  return info.fieldNames.map (name ++ ·)

partial def hierarchy (c : Ctx) (x hx : Expr) : M Unit := do
  let syms ← fieldsOf x
  let fields ← fieldsOf hx
  if let some proj := syms[0]? then
    let px := pf proj #[c.s,x]
    let ty ← whnf (← inferType px)
    if !ty.isForall then
      let some parent := fields[0]? | throwError "missing parent rules"
      hierarchy c px (pf parent #[c.s,x,hx])
      runLevel c x hx (syms.extract 1 syms.size) (fields.extract 1 fields.size)
      return
  runLevel c x hx syms fields

def runQuery (c : Ctx) (query : Name) : M Unit := do
  match_expr (← expose (pf query #[c.s,c.x])) with
  | Stage.Check _ n lot ix keep p =>
    withLocalDeclD `r (mkConst ``Row) fun r => do
      let v ← paramOf r
      let y ← asD c #[v] (p.beta #[r,c.i]) false false
      let q : Query := ⟨n,v,lot.beta #[r],ix.beta #[r],keep.beta #[r],p.beta #[r,c.i],y.val,y.proof⟩
      modify fun st => { st with query := some q }
  | _ => throwError "expected Stage.Check at {query}"

def withCtx {α : Type} (rules : Name) (k : Ctx → MetaM α) : MetaM α :=
  withLocalDecl `s .implicit (mkConst ``Stage) fun s => do
    let f := pf rules #[s]
    let .forallE _ ty .. ← whnf (← inferType f)
      | throwError "expected structure parameter"
    withLocalDeclD `x ty fun x =>
    withLocalDeclD `hx (mkApp f x) fun hx =>
    withLocalDeclD `i (slot s) fun i =>
      k ⟨s,x,hx,i⟩

/-- Pass the rules and optional query, normalized to clauses, to `k` in their local context. -/
public def withHigh {α : Type} (rules : Name) (query? : Option Name) (k : Ctx → High → MetaM α) : MetaM α :=
  withTransparency .all <| withCtx rules fun c => do
    let readHigh : M Unit := do
      hierarchy c c.x c.hx
      if let some q := query? then runQuery c q
    let (_,st) ← readHigh.run { toHigh := initial c.s }
    k c st.toHigh

end OAI.Tactic.FiniteModel.Front
