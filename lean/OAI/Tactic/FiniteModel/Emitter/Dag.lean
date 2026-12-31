module

public import OAI.Tactic.FiniteModel.Emitter.Base
public import OAI.Tactic.SIMD.Backend.Program
public import OAI.Tactic.SIMD.Reify.Optimize

/-!
# Building column programs and proofs

`c.sem` is the column of width `c.w` and length (of interest) `c.n`
denoted by a DAG node. Keep expressions fairly small by introducing
aliases. Column instructions explicit for most of the proof, and some read
back automatically for the final `Col.All` checks in individual lemmas.

Collect goals `Col.All _ c.sem`. Proof terms here have holes for them,
marked by free variables; to be filled in by running the SIMD backend.
-/

namespace OAI.Tactic.FiniteModel.Emitter
open SIMD

public theorem agree (w n) (x : Col w) : Col.Agree n x x := fun _ _ => rfl

public theorem agreeDrop (w n a b) (x : Col w) :
    Col.Agree n (Col.drop b (Col.drop a x)) (Col.drop (a+b) x) := by
  intro i _
  rw [Col.drop, Col.drop, Col.drop, Nat.add_assoc]

public meta section
open Lean Meta Backend

structure C where
  id : Nat
  n : Nat
  w : Nat
  sem : Expr
  size : Nat
deriving Inhabited

def C.N (c : C) := Emitter.N c.n
def C.W (c : C) := Emitter.N c.w

/-- Zero-extended column. -/
def C.table (c : C) := ap ``Col.get #[c.W,c.N,c.sem]

structure Context where
  simple : Bool
  session : Session
  file : Bin
  simplify : Reify.Bits → MetaM Reify.Optimize.Reduction

structure State where
  nodes : Array Node := #[]
  cols : Std.HashMap (Nat × Expr) C := {}
  runs : Std.HashMap (Nat × Expr × Expr) (C × Expr) := {}
  tables : Std.HashMap Expr (C × Expr) := {}
  goals : Array Nat := #[]
  holes : Std.HashMap FVarId Nat := {}

abbrev M := ReaderT Context (StateRefT State MetaM)

def session : M Session := return (← read).session
def setup : M Expr := return (← session).setup
def num : M Nat := do (← read).file.u

private def find? (n : Nat) (sem : Expr) : M (Option C) :=
  return (← get).cols[(n,sem)]?

private def remember (sem : Expr) (c : C) : M Unit :=
  modify fun s => { s with cols := s.cols.insert (c.n,sem) c }

private def emit (node : Node) (size : Nat) : M C := do
  let c : C := ⟨(← get).nodes.size,node.n,node.w,node.sem,size⟩
  modify fun s => { s with nodes := s.nodes.push node }
  remember node.sem c
  return c

def make (n w : Nat) (op : Op) (args : Array C) : M C := do
  let node := Node.withDefaultSem (← get).nodes {
    n, w, op, args := args.map (·.id)
  }
  if let some c ← find? n node.sem then return c
  let size := args.foldl (fun k a => k+a.size) 1
  if size ≤ 20 then emit node size
  else
    let sem ← auxDef (ty w) node.sem
    let c ← emit { node with sem } 0
    remember node.sem c
    return c

def lit (n w k : Nat) := make n w (.scalar (.lit k)) #[]
def packed (n w d : Nat) (e : Expr) := make n w (.packed d e) #[]
def index (n w : Nat) := make n w .index #[]
def yes (n : Nat) := lit n 1 1

namespace C

def cat (x y : C) := make (x.n+y.n) x.w .cat #[x,y]
def lookup (t i : C) := make i.n t.w .lookup #[t,i]
def extract (x : C) (s w : Nat) := make x.n w (.scalar (.extract s)) #[x]
def app (x y : C) := make x.n (x.w+y.w) (.scalar .app) #[x,y]
def mux (x y z : C) := make x.n y.w (.scalar .mux) #[x,y,z]
def not (x : C) := make x.n x.w (.scalar .not) #[x]
def and (x y : C) := make x.n x.w (.scalar .and) #[x,y]
def ult (x y : C) := make x.n 1 (.scalar .ult) #[x,y]
def eq (x y : C) := make x.n 1 (.scalar .eq) #[x,y]
def add (x y : C) := make x.n x.w (.scalar .add) #[x,y]
def sub (x y : C) := make x.n x.w (.scalar .sub) #[x,y]

end C

/-- Slice via cached dyadic windows, to amortize resize cost when there
are many small disjoint drops from one long column. Each parent window
strictly longer than requested range. -/
partial def C.drop (x : C) (k n : Nat) : M C := do
  let sem := ap ``Col.drop #[x.W,mkRawNatLit k,x.sem]
  if let some c ← find? n sem then return c
  if n != 0 && x.w != 0 then
    for bit in [9:17] do
      let step := 1 <<< bit
      let a := k/step*step
      let m := min step (x.n-a)
      if k+n ≤ a+m && n*3 ≤ m*2 && m*6 ≤ x.n*5 then
        let b := k-a
        let y ← C.drop x a m
        let z ← make n x.w (.drop b) #[y]
        let pf := ap ``agreeDrop #[x.W,z.N,mkRawNatLit a,mkRawNatLit b,x.sem]
        return ← emit { n, w := x.w, op := .change pf, args := #[z.id], sem } (x.size+1)
  make n x.w (.drop k) #[x]

open Reify (readNat)

/-- Read a column over other (known) columns, for operations occurring
in checks. Also used for trees of packed data. -/
partial def col (n : Nat) (e : Expr) : M C := do
  if let some c ← find? n e then return c
  let c ← match_expr e with
  | lane _ w data =>
    let some d := bigNat? (← val data.constName!) | throwError "expected packed numeral"
    packed n (← readNat w) d data
  | Col.cat _ m x y =>
    let k ← readNat m
    (← col k x).cat (← col (n-k) y)
  | Col.lookup _ _ m t i => (← col (← readNat m) t).lookup (← col n i)
  | Col.index w => index n (← readNat w)
  | Col.lit w k => lit n (← readNat w) (← readNat k)
  | Col.extract _ s w x => (← col n x).extract (← readNat s) (← readNat w)
  | Col.app _ _ x y => (← col n x).app (← col n y)
  | Col.mux _ x y z => (← col n x).mux (← col n y) (← col n z)
  | Col.not _ x => (← col n x).not
  | Col.and _ x y => (← col n x).and (← col n y)
  | Col.ult _ x y => (← col n x).ult (← col n y)
  | Col.eq _ x y => (← col n x).eq (← col n y)
  | Col.add _ x y => (← col n x).add (← col n y)
  | Col.sub _ x y => (← col n x).sub (← col n y)
  | _ =>
    let e' ← whnfCore e
    if e != e' then
      col n e'
    else
      let some e' ← unfoldDefinition? e | throwError "cannot read column {e.getAppFn}"
      col n e'
  remember e c
  return c

def data (n w : Nat) : M C := do
  col n (← (← read).file.col n w)

/-- Import a defined column, possibly with many chunks. Its value will
be defeq but not syntactically equal to the aliasing used here. Move to
the imported alias in one step. -/
def column (n : Nat) (e : Expr) : M C := do
  if let some c ← find? n e then return c
  let c ← col n (← val e.constName!)
  let pf ← auxThm (ap ``Col.Agree #[c.W,c.N,c.sem,e]) (ap ``agree #[c.W,c.N,e])
  emit { n, w := c.w, op := .change pf, args := #[c.id], sem := e } 0

private def goal (type : Expr) : M Expr := do
  let_expr Col.All n e := type | throwError "expected Col.All"
  let c ← col (← readNat n) e
  let id ← mkFreshFVarId
  modify fun s =>
    { s with goals := s.goals.push c.id, holes := s.holes.insert id s.goals.size }
  return mkFVar id

/-- Finish the application of a lemma. Remaining proof obligations
(final binders) are column assertions. -/
def checking (name : Name) (args : Array Expr) : M Expr := do
  let mut type := (← getConstInfo name).type
  for _ in args do
    unless type.isForall do throwError "overapplied {name}"
    type := type.bindingBody!
  let mut xs := args
  while type.isForall do
    xs := xs.push (← goal (type.bindingDomain!.instantiateRev xs))
    type := type.bindingBody!
  return ap name xs

end
end OAI.Tactic.FiniteModel.Emitter
