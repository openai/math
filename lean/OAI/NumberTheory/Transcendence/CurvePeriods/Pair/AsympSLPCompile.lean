module

public meta import OAI.NumberTheory.Transcendence.Arith.Scl.AppKey
public import OAI.NumberTheory.Transcendence.CurvePeriods.Pair.AsympSLPPrinciples
public meta import OAI.NumberTheory.Transcendence.CurvePeriods.Pair.AsympSLPEngine

/-!
# Compile inference rules to clauses

The basic assertions of the solver are described in Proxy. We have a bounded
vocabulary, generated from expressions in the input. This file deals with
compiling rules about these quantities down to clauses.

Each input or inference rule is a Boolean combination of atomic assertions.
Convert to CNF; simultaneously prepare justification for each clause. Rules
are applied statically (rule scheduling is in a separate file). They can fire
dynamically via propositional propagation during the search.
-/

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Pair.Ultra.SLP

public section

theorem modLeftZero (c : Cut) (x : Fam ℝ) : 0 ≲[c] x ↔ c.OK (-x) := by
  simp only [ModLE, zero_sub]

theorem modRightZero (c : Cut) (x : Fam ℝ) : x ≲[c] 0 ↔ c.OK x :=
  modLE_zero

namespace Propositional

variable (p q : Prop)

theorem noOr (a : ¬p) (b : ¬q) : ¬(p ∨ q) := not_or.mpr ⟨a,b⟩
theorem noImp (a : p) (b : ¬q) : ¬(p → q) := fun f => b (f a)
theorem impLeft (a : ¬p) : p → q := fun h => (a h).elim
theorem impRight (b : q) : p → q := fun _ => b
theorem noIffL (a : p) (b : ¬q) : ¬(p ↔ q) := fun f => b (f.mp a)
theorem noIffR (a : ¬p) (b : q) : ¬(p ↔ q) := fun f => a (f.mpr b)
theorem pullNot (f : p ↔ q) (b : ¬q) : ¬p := mt f.mp b

end Propositional
end

public meta section

open Lean Meta

open PriceTac (body family realType realBin?)
open Engine (Lit)
open Qq

/-! ## Expression helpers -/

def zero : Expr := q((0 : ℝ))
def one : Expr := q((1 : ℝ))
/-- Abstract over the step variable (loose bvar 0). -/
def fam (e : Expr) : Expr := (family e).eta
def famZero : Expr := fam zero
def famOne : Expr := fam one
def baseCut : Expr := mkConst ``base

def invOp : Expr := q((Inv.inv : ℝ → ℝ))
def mulOp : Expr := q((HMul.hMul : ℝ → ℝ → ℝ))
def mul (x y : Expr) : Expr := mkApp2 mulOp x y

def logOf (x : Expr) : Expr := fam (mkApp (mkConst ``Real.log) (body x))

def exponential (x : Expr) : Expr :=
  -- under binders
  fam (mkApp (mkConst ``Real.exp) (body (x.liftLooseBVars 0 1)))

def smallCut (x : Expr) : Expr := mkApp (mkConst ``subpower) (exponential x)

/-! ## Front-end state -/

/-- Front-end configuration after processing user options. -/
structure Config where
  unfoldConsts : Array Name := #[]
  unfoldLocals : Array FVarId := #[]
  useCanon : Bool := true

/-- The solver interface will use integer IDs for propositional atoms. Here we describe
what the atoms are. Expressions x, y represent real families; c, d represent cuts. -/
inductive Atom where
  | le (x y : Expr)
  | ne (x y : Expr)
  | ok (c x : Expr)
  | incl (c d : Expr)
  deriving Inhabited, BEq, Hashable

def Atom.prop : Atom → Expr
  | .le x y => mkApp2 (mkConst ``ELe) x y
  | .ne x y => mkApp2 (mkConst ``ENe) x y
  | .ok c x => mkApp2 (mkConst ``Cut.OK) c x
  | .incl c d => mkApp2 (mkConst ``Incl) c d

/-- A clause with a way of computing a proof (from proofs of each listed
literal). For clauses given to the solver, the conclusion proved is False. -/
structure Justified where
  cost : Nat
  lits : List Lit
  conclude : (Lit → Expr) → Expr
  deriving Inhabited

/-- A request for rule generation (e.g. collect the inference rules for a term).
See Generate. -/
inductive Job where
  | term (x : Expr)
  | cut (c : Expr)
  | scale (x : Expr)
  | large (x : Expr)
  | le (x y : Expr)
  | eq (x y : Expr)
  | gap (x y : Expr)
  | split (x y : Expr)
  | bridge (c x : Expr)
  | pair (x y : Expr)
  deriving BEq, Hashable

structure Anchor where
  cut : Expr
  small : Bool
  args : Array Expr

structure Multiplier where
  strict : Bool
  val : Expr
  proof : Expr

abbrev Clauses := List Justified

/-- State for rule compilation and generation. -/
structure State where
  cfg : Config := {}
  norm : Std.HashMap Expr Expr := {}
  canonState : OAI.NumberTheory.Transcendence.Arith.Scl.AppKey.CanonState := {}
  canonCache : Std.HashMap Expr Expr := {}
  atoms : Array Atom := #[]
  ids : Std.HashMap Atom Nat := {}
  clauses : Array Justified := #[]
  clauseSet : Std.HashSet (List Lit) := {}
  multipliers : Array Multiplier := #[]
  cache : Std.HashMap (Bool × Bool × Expr) Clauses := {}
  queue : Std.Queue Job := ∅
  seen : Std.HashSet Job := {}
  terms : Array Expr := #[]
  cuts : Array Expr := #[]
  anchors : Array Anchor := #[]
  bridges : Array (Expr × Expr) := #[]
  pairs : Array (Expr × Expr) := #[]

abbrev Compile := StateRefT State MetaM

/-- Cached syntactic βζη, also smoothing real division and cut abbreviations.
Assumes standard real operations. -/
partial def normalize (e : Expr) : Compile Expr := do
  if let some v := (← get).norm[e]? then return v
  Core.checkSystem "scale normalize"
  let v ← withIncRecDepth do
    match e with
    | .app f a =>
      let f ← normalize f
      let a ← normalize a
      if f.isLambda then normalize (f.bindingBody!.instantiate1 a)
      else if f.isConstOf ``little then pure (smallCut a)
      else if f.isConstOf ``big then pure (mkApp (mkConst ``power) (exponential a))
      else
        let e := e.updateApp! f a
        if let some (x, y) := realBin? e ``HDiv.hDiv then pure (mul x (mkApp invOp y))
        else pure e
    | .mdata _ b => normalize b
    | .letE _ _ a b _ => normalize (b.instantiate1 (← normalize a))
    | .lam _ d b _ =>
      return (e.updateLambdaE! (← normalize d) (← normalize b)).eta
    | .forallE _ d b _ =>
      return e.updateForallE! (← normalize d) (← normalize b)
    | .proj _ _ b => return e.updateProj! (← normalize b)
    | _ => pure e
  modify fun s => {s with norm := s.norm.insert e v}
  return v

def preprocess (e : Expr) : Compile Expr := do
  let cfg := (← get).cfg
  let mut e := e
  unless cfg.unfoldLocals.isEmpty do
    e ← zetaDeltaFVars e cfg.unfoldLocals
  unless cfg.unfoldConsts.isEmpty do
    e ← deltaExpand e cfg.unfoldConsts.contains
  if e.hasMVar then
    throwError "scale_lp: metavariables in {e}"
  normalize e

/-- Smooth differences in implicit arguments. On expressions closed in context,
without metavariables. -/
def key (e : Expr) : Compile Expr := do
  unless (← get).cfg.useCanon do return e
  if let some k := (← get).canonCache[e]? then return k
  let init ← modifyGet fun s => (s.canonState, {s with canonState := {}})
  let (k, st) ← withTransparency .instances (OAI.NumberTheory.Transcendence.Arith.Scl.AppKey.canon e init)
  modify fun s => {s with canonState := st, canonCache := s.canonCache.insert e k}
  return k

def Atom.keyed : Atom → Compile Atom
  | .le x y => return .le (← key x) (← key y)
  | .ne x y => return .ne (← key x) (← key y)
  | .ok c x => return .ok (← key c) (← key x)
  | .incl c d => return .incl (← key c) (← key d)

def request (job : Job) : Compile Unit := do
  unless (← get).seen.contains job do
    modify fun s => {s with seen := s.seen.insert job, queue := s.queue.enqueue job}

/-! ## Compilation to CNF

For a signed formula and each clause of its CNF, we record how assuming
all literals (in "forbidden" convention) in this clause gives a proof
of the formula with **opposite** sign.
-/

private def atomId (a : Atom) : Compile Nat := do
  let k ← a.keyed
  if let some i := (← get).ids[k]? then return i
  modifyGet fun s =>
    let i := s.atoms.size
    (i, {s with atoms := s.atoms.push a, ids := s.ids.insert k i})

private def atom (pos : Bool) (a : Atom) : Compile Clauses := do
  let l := 2 * (← atomId a) + pos.toNat
  return [⟨1, [l], fun env => env l⟩]

private def single (h : Expr) : Clauses := [⟨1, [], fun _ => h⟩]

private def post (f : Expr) (xs : Clauses) : Clauses :=
  xs.map fun x => ⟨x.cost + 1, x.lits, fun env => mkApp f (x.conclude env)⟩

private def cross (f : Expr) (xs ys : Clauses) : Compile Clauses := do
  if xs.length * ys.length > 4096 then
    throwError "scale_lp: CNF would be too large"
  return xs.flatMap fun x => ys.map fun y =>
    ⟨x.cost + y.cost + 1, x.lits ++ y.lits, fun env => mkApp2 f (x.conclude env) (y.conclude env)⟩

/-- Instantiate a theorem, returning type (normalized) and proof. -/
def instantiateRule (name : Name) (args : Array Expr) : Compile (Expr × Expr) := do
  let mut t := (← getConstInfo name).type
  for _ in args do
    t := t.bindingBody!
  return (← normalize (t.instantiateRev args), mkAppN (mkConst name) args)

inductive Relation where
  | le | lt | eq | ne

structure Comparison where
  rel : Relation
  type : Expr
  lhs : Expr
  rhs : Expr

def comparison? (e : Expr) : Option Comparison := Id.run do
  match_expr (meta := false) e with
  | LE.le α _ a b => return some ⟨.le, α, a, b⟩
  | LT.lt α _ a b => return some ⟨.lt, α, a, b⟩
  | GE.ge α _ b a => return some ⟨.le, α, a, b⟩
  | GT.gt α _ b a => return some ⟨.lt, α, a, b⟩
  | Eq α a b => return some ⟨.eq, α, a, b⟩
  | Ne α a b => return some ⟨.ne, α, a, b⟩
  | _ => return none

private def Relation.castRule (r : Relation) (nat : Bool) : Name :=
  if nat then
    match r with
    | .le => ``natLe
    | .lt => ``natLt
    | .eq => ``natEq
    | .ne => ``natNe
  else
    match r with
    | .le => ``intLe
    | .lt => ``intLt
    | .eq => ``intEq
    | .ne => ``intNe

open PriceProof (NN NZ)
open Propositional

private def readLe (collect pos : Bool) (x y : Expr) : Compile Clauses := do
  if collect then request (.le x y)
  atom pos (.le x y)

private def readNe (collect pos : Bool) (x y : Expr) : Compile Clauses := do
  if collect then request (.eq x y)
  atom pos (.ne x y)

private def readIncl (collect pos : Bool) (x y : Expr) : Compile Clauses := do
  if collect then
    request (.cut x)
    request (.cut y)
  atom pos (.incl x y)

mutual
/-- Clauses for p (if pos) or its negation. If collect, *also* make
rule-generation requests (based e.g. on the terms appearing in p). -/
private partial def block (collect pos : Bool) (p : Expr) : Compile Clauses := do
  if let some xs := (← get).cache[(collect,pos,p)]? then return xs
  Core.checkSystem "scale formula"
  let xs ← withIncRecDepth <| blockCore collect pos p
  if xs.length > 4096 || xs.any (fun x => x.cost > 1024) then throwError "scale_lp: CNF too large"
  modify fun s => {s with cache := s.cache.insert (collect,pos,p) xs}
  return xs

private partial def via (collect pos : Bool) (rule : Name) (args : Array Expr) :
    Compile Clauses := do
  let (t,h) ← instantiateRule rule args
  let p := t.getArg! 0
  let q := t.getArg! 1
  let xs ← block collect pos q
  let f := mkApp3 (mkConst (if pos then ``pullNot else ``Iff.mpr)) p q h
  return post f xs

private partial def event (collect pos : Bool) (arg : Expr) : Compile Clauses := do
  let p := body arg
  if let some ⟨r, α, a, b⟩ := comparison? p then
    let x := fam a
    let y := fam b
    if α == realType then
      match r with
      | .le => readLe collect pos x y
      | .ne => readNe collect pos x y
      | .lt => via collect pos ``evLT #[x,y]
      | .eq => via collect pos ``evEQ #[x,y]
    else if α.isConstOf ``Nat || α.isConstOf ``Int then
      via collect pos (r.castRule (α.isConstOf ``Nat)) #[x,y]
    else
      throwError "scale_lp: unsupported comparison in event {arg}"
  else if p.isForall && !p.bindingBody!.hasLooseBVar 0 then
    via collect pos ``ev_imp #[fam p.bindingDomain!, fam (p.bindingBody!.lowerLooseBVars 1 1)]
  else
    match_expr (meta := false) p with
    | And a b => via collect pos ``ev_and #[fam a,fam b]
    | Or a b => via collect pos ``ev_or #[fam a,fam b]
    | Not a => via collect pos ``ev_not #[fam a]
    | Iff a b => via collect pos ``evIff #[fam a,fam b]
    | True => via collect pos ``ev_const #[p]
    | False => via collect pos ``ev_const #[p]
    | _ => throwError "scale_lp: unsupported event {arg}"

private partial def onNot (collect pos : Bool) (a : Expr) : Compile Clauses := do
  let xs ← block collect (!pos) a
  if pos then return post (mkApp (mkConst ``not_not_intro) a) xs
  else return xs

private partial def blockCore (collect pos : Bool) (p : Expr) : Compile Clauses := do
  let f (a b : Expr) (n : Name) := mkApp2 (mkConst n) a b
  if p.isForall && p.isArrow then
    let a := p.bindingDomain!
    let b := p.bindingBody!
    let xs ← block collect (!pos) a
    let ys ← block collect pos b
    if pos then return ← cross (f a b ``noImp) xs ys
    else return post (f a b ``impLeft) xs ++ post (f a b ``impRight) ys
  match_expr (meta := false) p with
  | Not a => onNot collect pos a
  | And a b =>
    let xs ← block collect pos a
    let ys ← block collect pos b
    if pos then
      return post (f a b ``not_and_of_not_left) xs ++ post (f a b ``not_and_of_not_right) ys
    else cross (f a b ``And.intro) xs ys
  | Or a b =>
    let xs ← block collect pos a
    let ys ← block collect pos b
    if pos then cross (f a b ``noOr) xs ys
    else return post (f a b ``Or.inl) xs ++ post (f a b ``Or.inr) ys
  | Iff a b =>
    let na ← block collect true a
    let ya ← block collect false a
    let nb ← block collect true b
    let yb ← block collect false b
    if pos then
      return (← cross (f a b ``noIffL) ya nb) ++ (← cross (f a b ``noIffR) na yb)
    else
      return (← cross (f a b ``iff_of_true) ya yb) ++ (← cross (f a b ``iff_of_false) na nb)
  | True => return if pos then [] else single (mkConst ``True.intro)
  | False => return if pos then single (mkConst ``not_false) else []
  | Ev a => event collect pos a
  | ELe x y => readLe collect pos x y
  | ENe x y => readNe collect pos x y
  | NN x => readLe collect pos famZero x
  | NZ x => readNe collect pos x famZero
  | Cut.OK c x =>
    if collect then
      request (.cut c)
      request (.term x)
      request (.bridge c x)
    atom pos (.ok c x)
  | Incl c d => readIncl collect pos c d
  | Price c x y =>
    if collect then
      request (.term x)
      request (.term y)
      request (.pair x y)
      request (.cut c)
    via false pos ``priceIff #[c,x,y]
  | Saving c x y => via collect pos ``savingIff #[c,x,y]
  | Comparable c x y => via collect pos ``comparableIff #[c,x,y]
  | ModLE c x y =>
    if collect then
      request (.term x)
      request (.term y)
      request (.cut c)
      request (.bridge c x)
      request (.bridge c y)
      request (.pair x y)
    if (body x).nat? == some 0 then via false pos ``modLeftZero #[c,y]
    else if (body y).nat? == some 0 then via false pos ``modRightZero #[c,x]
    else via false pos ``modLeIff #[c,x,y]
  | ModLT c x y => via collect pos ``modLtIff #[c,x,y]
  | ModEq c x y => via collect pos ``modEqIff #[c,x,y]
  | Large x =>
    if collect then request (.scale x)
    via false pos ``largeIff #[x]
  | Gap x y =>
    if collect then
      request (.gap x y)
      request (.pair x y)
    via collect pos ``gapIff #[x,y]
  | Split x y =>
    if collect then
      request (.split x y)
      request (.pair x y)
    via collect pos ``splitIff #[x,y]
  | Filter.Eventually t a _ =>
    unless t.isConstOf ``Step do throwError "scale_lp: expected event on Step"
    unless ← isDefEq p (mkApp (mkConst ``Ev) a) do
      throwError "scale_lp: expected event on the steps filter"
    event collect pos a
  | _ =>
    let some ⟨r, α, x, y⟩ := comparison? p | throwError "scale_lp: unsupported input {p}"
    if α.isConstOf ``Cut then
      match r with
      | .le => readIncl collect pos x y
      | .lt => via collect pos ``cutLt #[x,y]
      | .eq => via collect pos ``cutEq #[x,y]
      | .ne => onNot collect pos (mkApp3 (mkConst ``Eq [1]) α x y)
    else
      via collect pos ``liftEvent #[p]
end

private def clean? (lits : List Lit) : Option (List Lit) := Id.run do
  let mut seen : Std.HashSet Lit := ∅
  let mut out := []
  for l in lits do
    if seen.contains l then continue
    if seen.contains (Engine.neg l) then return none
    seen := seen.insert l
    out := l :: out
  return some out.reverse

/-- Compile a proved fact. The formula should be normalized. -/
def compileProp (collect : Bool) (p proof : Expr) : Compile Unit := do
  for c in ← block collect true p do
    if let some lits := clean? c.lits then
      unless (← get).clauseSet.contains lits do
        let concl env := mkApp (c.conclude env) proof
        modify fun s => {s with
          clauses := s.clauses.push ⟨c.cost + 1, lits, concl⟩
          clauseSet := s.clauseSet.insert lits}

/-- Compile a rule instance; by default, don't request discovering further terms
inside it. -/
def rule (name : Name) (args : Array Expr) (collect : Bool := false) : Compile Unit := do
  let (p,h) ← instantiateRule name args
  compileProp collect p h

def startFact (proof : Expr) (addMultiplier : Bool) : Compile Unit := do
  if proof.hasMVar then throwError "scale_lp: metavariables in input"
  let t ← instantiateMVars (← inferType proof)
  unless ← isProp t do throwError "scale_lp: expected a proof, got {proof}"
  let p ← preprocess t
  compileProp true p proof
  if addMultiplier then
    let err := m!"scale_lp: expected real inequality for multiplier, got {p}"
    let some ⟨r, α, x, y⟩ := comparison? p | throwError err
    unless α == realType do throwError err
    let strict ← match r with
      | .lt => pure true
      | .le => pure false
      | _ => throwError err
    let m ← if x.nat? == some 0 then
      pure ({strict, val := y, proof} : Multiplier)
    else do
      let diff := if strict then ``PriceProof.diffPos else ``PriceProof.diffNonneg
      let (p',h) ← instantiateRule diff #[x,y,proof]
      pure ⟨strict, p'.appArg!, h⟩
    modify fun s => {s with multipliers := s.multipliers.push m}

end
end OAI.NumberTheory.Transcendence.CurvePeriods.Pair.Ultra.SLP
