module

public import OAI.Tactic.FiniteModel.Front.Proof
public import OAI.Tactic.SIMD.Reify.Interface

/-!
# Intermediate representation (after clausification, before word reification)
-/

public meta section
namespace OAI.Tactic.FiniteModel.Front
open Lean Meta SIMD

/-- Four fixed fvars during clausification: stage, structure interpreting user
symbols, hypothesis that its rules hold, generic slot. -/
structure Ctx where
  s : Expr
  x : Expr
  hx : Expr
  i : Expr

def slot (s : Expr) : Expr := mkApp (mkConst ``Stage.Slot) s

def lam (n : Name) (d body : Expr) : Expr := mkLambda n .default d body

def Ctx.bind (c : Ctx) (e : Expr) : Expr :=
  lam `i (slot c.s) (e.abstract #[c.i])

def top : Expr := mkConst ``True
def bot : Expr := mkConst ``False
def ttProof : Expr := mkConst ``True.intro

def signed (e : Expr) (neg : Bool) : Expr := if neg then mkNot e else e

def pf (n : Name) (args : Array Expr) : Expr := mkAppN (mkConst n) args

/-- Data parameter. The fvars allow this meta AST to include open terms.
To work in `MetaM` use `withExistingLocalDecls`. -/
structure Param where
  d : LocalDecl
  codec : Expr
  w : Nat
deriving Inhabited

def paramOf (x : Expr) : MetaM Param := do
  let d ← x.fvarId!.getDecl
  if d.type.hasFVar then throwError "type {d.type} must be closed"
  let (codec,w) ← Reify.synthCodec d.type
  return { d, codec, w }

def Param.f (p : Param) : Expr := p.d.toExpr

def Param.bind (p : Param) (e : Expr) : Expr :=
  lam p.d.userName p.d.type (e.abstract #[p.f])

def vals (ps : Array Param) : Array Expr := ps.map Param.f

def paramsFn (ps : Array Param) (e : Expr) : Expr :=
  ps.foldr (fun p => lam p.d.userName p.d.type) (e.abstract (vals ps))

/-- A symbol plus rigidity data. Some are auxiliaries (Tseitin gates). -/
structure Sym where
  /-- Fully qualified projection. `none` for the dummy symbol and auxiliaries. -/
  name? : Option Name
  params : Array Param
  /-- Proposition giving the meaning of this symbol on parameters `params`. -/
  atom : Expr
  /-- Rigidity guard. -/
  rigid : Expr
  /-- Proof of `rigid → s.Rigid fun i => atom`. -/
  proof : Expr
  /-- For auxiliaries, index of clause defining it (same parameter layout). -/
  rule? : Option Nat
deriving Inhabited

/-- High-level literal expression. -/
structure Lit where
  id : Nat
  neg : Bool
  args : Array Expr
deriving Inhabited

abbrev Bounds := Expr × Expr

/-- Expression for the finite disjunction in one clause schema.
The expressions in the tree (`args` of literals, guards, bounds) are pure
data expressions in parameter fvars and `s.lot`. The clausifier arranges
that loops do not nest. -/
inductive D where
  | lit (l : Lit)
  | or (a b : D)
  | guard (p : Expr) (a : D)
  | loop (x : Param) (bounds : Option Bounds) (a : D)
deriving Inhabited

def mkEx (ty f : Expr) : Expr :=
  mkApp2 (mkConst ``Exists [.one]) ty f

def loopExpr (p : Param) (bounds : Option Bounds) (a : Expr) : Expr :=
  let f := p.bind a
  if let some (lo,hi) := bounds then
    pf ``ExRange #[mkRawNatLit p.w,lo,hi,f]
  else mkEx p.d.type f

def Lit.expr (syms : Array Sym) (l : Lit) : Expr :=
  let s := syms[l.id]!
  signed (s.atom.replaceFVars (vals s.params) l.args) l.neg

def D.expr (syms : Array Sym) : D → Expr
  | .lit l => l.expr syms
  | .or a b => mkOr (a.expr syms) (b.expr syms)
  | .guard p a => mkAnd p (a.expr syms)
  | .loop x bounds a => loopExpr x bounds (a.expr syms)

/-- Rule validity proposition at its parameters:
`guard → [s.In lo hi →] Q i, ([head ↔] body)`,
where `Q` is ∃ if `want`, else ∀. -/
structure Rule where
  /-- Fully qualified projection. `none` for dummy rules and auxiliaries. -/
  name? : Option Name
  params : Array Param
  guard : Expr
  range : Option Bounds
  want : Bool
  head : Option Lit
  body : D
  proof : Expr
deriving Inhabited

structure Query where
  n : Expr
  row : Param
  lot : Expr
  ix : Expr
  keep : Expr
  target : Expr
  body : D
  /-- Equivalence: clause body ↔ user query body. -/
  proof : Expr
deriving Inhabited

structure High where
  syms : Array Sym
  rules : Array Rule
  query : Option Query
deriving Inhabited

def one : Lit := ⟨0,false,#[]⟩

def initial (s : Expr) : High where
  syms := #[⟨none,#[],top,top,pf ``Pf.rTrue #[s],none⟩]
  rules := #[
    ⟨none,#[],top,none,false,none,.lit one,pf ``Pf.dummy #[s]⟩,
    ⟨none,#[],top,none,true,none,.or (.lit {one with neg := true}) (.lit one),
      pf ``Pf.dummyGoal #[s]⟩]
  query := none

def inProp (s : Expr) (rg : Bounds) : Expr := pf ``Stage.In #[s,rg.1,rg.2]

/-- Wrap consequent in two hypotheses. -/
def hyps (s g : Expr) (rg : Option Bounds) (f : Expr → Option Expr → MetaM Expr) : MetaM Expr :=
  withLocalDeclD `h g fun h => do
    match rg with
    | none => mkLambdaFVars #[h] (← f h none)
    | some r =>
      withLocalDeclD `h' (inProp s r) fun h' => do
        mkLambdaFVars #[h,h'] (← f h (some h'))

def impossible (c : Ctx) (e : Expr) : Expr :=
  pf ``Pf.rNone #[c.s,c.bind e]

/-- Clausifier state. -/
structure St extends High where
  /-- Projection to id. -/
  proj : NameMap Nat := {}
  /-- Cache by gate proposition (abstracted over data params). -/
  gates : Std.HashMap Expr Nat := {}
  /-- For recognizing pure guards. -/
  pureCache : Std.HashMap Expr Bool := {}

abbrev M := StateRefT St MetaM

end OAI.Tactic.FiniteModel.Front
