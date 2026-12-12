module

public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Trace
public meta import Lean.Elab.Tactic.Basic

/-!
Circuit tactic implementation: metaprogramming and structural gate support.
-/

@[expose] public section
namespace OAI.NumberTheory.Transcendence.Schanuel.Circuit

public meta section
namespace Script
open Checks Lean Meta

/-- A binary shape of terms. -/
inductive Tree (α : Type) where
  | o : Tree α
  | l : α → Tree α
  | p : Tree α → Tree α → Tree α
  deriving Inhabited, BEq

namespace Tree

variable {α β : Type}

def size : Tree α → Nat
  | .o => 0
  | .l _ => 1
  | .p x y => x.size + y.size

def map (f : α → β) : Tree α → Tree β
  | .o => .o
  | .l a => .l (f a)
  | .p x y => .p (map f x) (map f y)

def stamp (k : Nat) : Tree α → Tree (α × Nat)
  | .o => .o
  | .l a => .l (a,k)
  | .p x y => .p (x.stamp k) (y.stamp (k+x.size))

def flat : Tree α → List α
  | .o => []
  | .l a => [a]
  | .p x y => x.flat ++ y.flat

end Tree

/-- The world context of the expression to solve. -/
structure Cx where
  u : Level
  r : Expr
  w : Expr
  co? : Option Expr
  deriving Inhabited

/-- A register. -/
structure R where
  cx : Cx
  e : Expr
  deriving Inhabited

instance : Coe R Expr := ⟨R.e⟩

def Cx.f (c : Cx) (nm : Name) (args : Array Expr) : Expr :=
  mkAppN (mkApp2 (mkConst nm [c.u]) c.r c.w) args

def Cx.o (c : Cx) : R :=
  ⟨c, c.f ``unitR #[]⟩

def R.p (a b : R) : R :=
  ⟨a.cx, a.cx.f ``pair #[a,b]⟩

def Tree.reg {α : Type} (c : Cx) (f : α → R) : Tree α → R
  | .o => c.o
  | .l a => f a
  | .p x y => (x.reg c f).p (y.reg c f)

/-- A gate: Lean expression plus both register types. -/
structure G where
  a : R
  b : R
  e : Expr
  deriving Inhabited

instance : Coe G Expr := ⟨G.e⟩

namespace G

def idG (a : R) : G :=
  ⟨a,a,a.cx.f ``GateSystem.idG #[a]⟩

def cx (g : G) : Cx := g.a.cx

def ty (g : G) : Expr := g.cx.f ``Gate #[g.a,g.b]

def inv (g : G) : G :=
  ⟨g.b,g.a,g.cx.f ``invG #[g.a,g.b,g]⟩

def par (g h : G) : G :=
  ⟨g.a.p h.a,g.b.p h.b,g.cx.f ``GateSystem.par #[g.a,h.a,g.b,h.b,g,h]⟩

def seq (g h : G) : G :=
  ⟨g.a,h.b,g.cx.f ``GateSystem.seq #[g.a,g.b,h.b,g,h]⟩

def assoc (a b c : R) : G :=
  ⟨(a.p b).p c,a.p (b.p c),a.cx.f ``assocG #[a,b,c]⟩

def swap (a b : R) : G :=
  ⟨a.p b,b.p a,a.cx.f ``swapG #[a,b]⟩

def left (a : R) : G :=
  ⟨a.cx.o.p a,a,a.cx.f ``leftG #[a]⟩

def right (a : R) : G :=
  ⟨a.p a.cx.o,a,a.cx.f ``rightG #[a]⟩

end G

/-- Gate syntax tree, with cached operands. -/
inductive GTree where
  | atom (g : G)
  | idG (a : R)
  | inv (g : G) (x : GTree)
  | par (g h : G) (x y : GTree)
  | seq (g h : G) (x y : GTree)
  | assoc (a b c : R)
  | swap (a b : R)
  | left (a : R)
  | right (a : R)
  deriving Inhabited

def GTree.g : GTree → G
  | atom g => g
  | idG a => .idG a
  | inv g _ => g.inv
  | par g h .. => g.par h
  | seq g h .. => g.seq h
  | assoc a b c => .assoc a b c
  | swap a b => .swap a b
  | left a => .left a
  | right a => .right a

def GTree.allPerm : GTree → Bool
  | atom .. => false
  | inv _ x => x.allPerm
  | par _ _ x y | seq _ _ x y => x.allPerm && y.allPerm
  | _ => true

def GTree.i (x : GTree) : GTree := .inv x.g x

def GTree.p (x y : GTree) : GTree := .par x.g y.g x y
def GTree.s (x y : GTree) : GTree := .seq x.g y.g x y

def GTree.hop (a b c : R) : GTree :=
  (assoc a b c).i.s (((swap a b).p (idG c)).s (assoc b a c))

def GTree.tour {α : Type} (rev : Bool) (input : Tree α) : GTree → Option (Tree α)
  | atom .. => none
  | idG .. => some input
  | inv _ t => t.tour (!rev) input
  | par _ _ x y => do
    let .p l r := input | none
    return .p (← x.tour rev l) (← y.tour rev r)
  | seq _ _ x y =>
    if rev then y.tour rev input >>= fun m => x.tour rev m
    else x.tour rev input >>= fun m => y.tour rev m
  | assoc .. =>
    if rev then match input with
      | .p a (.p b c) => some (.p (.p a b) c)
      | _ => none
    else match input with
      | .p (.p a b) c => some (.p a (.p b c))
      | _ => none
  | swap .. => match input with | .p a b => some (.p b a) | _ => none
  | left .. =>
    if rev then some (.p .o input)
    else match input with | .p .o a => some a | _ => none
  | right .. =>
    if rev then some (.p input .o)
    else match input with | .p a .o => some a | _ => none

/-- Model and `Wires`. -/
structure V where
  cx : Cx
  v : Level
  x : Expr
  w : Expr
  deriving Inhabited

namespace V

def lemmaApp (v : V) (nm : Name) (reg : Array Expr) (tail : Array Expr) : Expr :=
  mkAppN (mkApp2 (mkAppN (mkApp2 (mkConst nm [v.cx.u,v.v]) v.cx.r v.cx.w) reg) v.x v.w) tail

def wiring (v : V) : Expr := v.lemmaApp ``Wires.toWiring #[] #[]

def op (v : V) (nm : Name) (args : Array Expr) : Expr :=
  mkAppN (mkApp4 (mkConst nm [v.cx.u,v.v]) v.cx.r v.cx.w v.x v.wiring) args

def vacE (v : V) : Expr := v.op ``vac #[]

def pairE (v : V) (a b : R) (x y : Expr) : Expr := v.op ``pack #[a,b,x,y]

def runE (v : V) (g : G) (x : Expr) : Expr := v.op ``run #[g.a,g.b,g,x]

end V

/-- State syntax for pure states. -/
inductive WS where
  | o (v : V)
  | l (v : V) (a : R) (e : Expr)
  | pair (v : V) (a : R) (e : Expr) (x y : WS)
  deriving Inhabited

namespace WS

def v : WS → V
  | .o v | .l v .. | .pair v .. => v

def a : WS → R
  | .o v => v.cx.o
  | .l _ a _ | .pair _ a .. => a

def e : WS → Expr
  | .o v => v.vacE
  | .l _ _ x | .pair _ _ x .. => x

instance : Coe WS Expr := ⟨e⟩

def p (x y : WS) : WS := .pair x.v (x.a.p y.a) (x.v.pairE x.a y.a x y) x y

def tree : WS → Tree (R × Expr)
  | .o .. => .o
  | .l _ a e => .l (a,e)
  | .pair _ _ _ x y => .p x.tree y.tree

end WS

def pairFail {α} : Except String α :=
  throw "structural simulation didn't encounter a pair at the expected register"

def GTree.trace (v : V) (rev : Bool) (x : WS) : GTree → Except String (WS × Expr)
  | atom .. => throw "expected a structural circuit"
  | idG _ => return (x,v.lemmaApp ``run_id #[] #[x.a,x])
  | inv g t => do
    let (y,p) ← t.trace v (!rev) x
    -- certificate always points forwards
    let (i,o) := if rev then (x,y) else (y,x)
    return (y,v.lemmaApp ``ev_inv #[g.a,g.b] #[g,i,o,p])
  | par g h s t => do
    let .pair _ _ _ l r := x | pairFail
    let (a,p) ← s.trace v rev l
    let (b,q) ← t.trace v rev r
    let (i,o) := if rev then ((a,b),(l,r)) else ((l,r),(a,b))
    return (a.p b,v.lemmaApp ``ev_par #[g.a,h.a,g.b,h.b]
      #[g,h,i.1,i.2,o.1,o.2,p,q])
  | seq g h s t => do
    if rev then
      let (m,q) ← t.trace v rev x
      let (i,p) ← s.trace v rev m
      return (i,v.lemmaApp ``ev_seq #[g.a,g.b,h.b] #[g,h,i,m,x,p,q])
    else
      let (m,p) ← s.trace v rev x
      let (o,q) ← t.trace v rev m
      return (o,v.lemmaApp ``ev_seq #[g.a,g.b,h.b] #[g,h,x,m,o,p,q])
  | swap a b => do
    let .pair _ _ _ l r := x | pairFail
    let (i,j) := if rev then (r,l) else (l,r)
    return (r.p l,v.lemmaApp ``run_swap #[] #[a,b,i,j])
  | assoc a b c => do
    if rev then
      let .pair _ _ _ l (.pair _ _ _ m r) := x | pairFail
      return ((l.p m).p r,v.lemmaApp ``run_assoc #[] #[a,b,c,l,m,r])
    else
      let .pair _ _ _ (.pair _ _ _ l m) r := x | pairFail
      return (l.p (m.p r),v.lemmaApp ``run_assoc #[] #[a,b,c,l,m,r])
  | left a => do
    if rev then return (.p (.o v) x,v.lemmaApp ``run_left #[] #[a,x])
    let .pair _ _ _ (.o ..) r := x | pairFail
    return (r,v.lemmaApp ``run_left #[] #[a,r])
  | right a => do
    if rev then return (x.p (.o v),v.lemmaApp ``run_right #[] #[a,x])
    let .pair _ _ _ l (.o ..) := x | pairFail
    return (l,v.lemmaApp ``run_right #[] #[a,l])

/-- A rich family, used for proving equality of structural gates via tokens. -/
structure Farm where
  a : R
  sample : Expr
  test : Expr → WS
  rich : Expr

def Farm.fn (f : Farm) : Expr :=
  mkLambda `x .default f.sample (f.test (.bvar 0))

/-- Construct a rich family on a register tree. Uses a model (assumed small)
and token. Inputs closed (no loose bvars). -/
def Tree.farm (v : V) (t : Expr) : Tree R → Farm
  | .l a => {
      a
      sample := mkApp v.x a
      test := .l v a
      rich := v.lemmaApp ``richLeaf #[] #[t,a] }
  | .o => {
      a := v.cx.o
      sample := mkConst ``PUnit [1]
      test := fun _ => .o v
      rich := v.lemmaApp ``richVac #[] #[t] }
  | .p a b =>
    let x := a.farm v t
    let y := b.farm v t
    {
      a := x.a.p y.a
      sample := mkApp2 (mkConst ``Prod [.zero,.zero]) x.sample y.sample
      test := fun z => (x.test (mkProj ``Prod 0 z)).p (y.test (mkProj ``Prod 1 z))
      rich := v.lemmaApp ``richPair #[x.a,y.a]
        #[t,x.sample,y.sample,x.fn,y.fn,x.rich,y.rich] }

def tr (u : Level) (α x y z p q : Expr) : Expr :=
  mkApp6 (mkConst ``Eq.trans [u.succ]) α x y z p q

def sym (u : Level) (α x y p : Expr) : Expr :=
  mkApp4 (mkConst ``Eq.symm [u.succ]) α x y p

def refl (u : Level) (α x : Expr) : Expr :=
  mkApp2 (mkConst ``Eq.refl [u.succ]) α x

/-- Split a syntactic register into its binary-tree shape, recognizing
also `Prod` and `Unit` in the world of small types. Tactic-level canonical
shape (if shapes disagree, use `change`). -/
partial def R.tree (a : R) : Tree R := Id.run do
  let e := a.e.headBeta.cleanupAnnotations
  if e.isAppOfArity ``pair 4 || (e.isAppOfArity ``Prod 2 && a.cx.r.isSort) then
    return .p (R.tree ⟨a.cx,e.appFn!.appArg!⟩) (R.tree ⟨a.cx,e.appArg!⟩)
  if e.isAppOfArity ``unitR 2 ||
      (a.cx.r.isSort && (e.isConstOf ``PUnit || e.isConstOf ``Unit)) then return .o
  return .l a

def Cx.smallCls (c : Cx) (nm : Name) (args : Array Expr) : Expr :=
  mkAppN (mkApp2 (mkConst nm [c.u, .zero]) c.r c.w) args

/-- Coherence checker for structural gates. -/
def structural (g h : GTree) : MetaM Expr := do
  let s := g.g
  let t := h.g
  if s.e == t.e then return refl .zero s.ty s
  let c := s.cx
  let some co := c.co? | throwError "need coherence"
  let ext := c.f ``Coherent.ext #[co,s.a,s.b,s,t]
  withLocalDeclD `X (← mkArrow c.r (.sort 1)) fun x =>
  withLocalDecl `w .instImplicit (c.smallCls ``Wires #[x]) fun w =>
  withLocalDeclD `token (c.smallCls ``Token #[x,w]) fun tk => do
    let v : V := ⟨c,.zero,x,w⟩
    let f := s.a.tree.farm v tk
    let q ← withLocalDeclD `s f.sample fun l => do
      let i := f.test l
      let (y,p) ← ofExcept (g.trace v false i)
      let (z,q) ← ofExcept (h.trace v false i)
      unless y.e == z.e || (← isDefEq y z) do
        throwError "wire routes don't match"
      let Y := mkApp x s.b
      mkLambdaFVars #[l] <|
        tr .zero Y (v.runE s i) y (v.runE t i) p
          (sym .zero Y (v.runE t i) z q)
    let r := v.lemmaApp ``richRun #[s.a,s.b] #[tk,f.sample,f.fn,s,t,f.rich,q]
    return mkApp ext (← mkLambdaFVars #[x,w,tk] r)

namespace GTree
/-- Simplify composition syntax for reuse. No proof constructed: used only
when free to choose expression. -/
def thenS (g h : GTree) : GTree :=
  match g, h with
  | .idG _, _ => h
  | _, .idG _ => g
  | _, _ => g.s h

def both (g h : GTree) : GTree :=
  match g, h with
  | .idG a, .idG b => idG (a.p b)
  | _, _ => g.p h

end GTree

/-- Partition the non-unit leaves (also unit-aware). -/
structure Cut (α : Type) where
  l : Tree α
  r : Tree α
  via : GTree /- input → pair -/

variable {α : Type}

/-- Partition a tree when both colours occur. -/
def Tree.splitBoth (c : Cx) (regOf : α → R) (red : α → Bool) :
    Tree α → Option (Cut α)
  | .p x y => do
    let a := x.reg c regOf
    let b := y.reg c regOf
    -- monochromatic children?
    let xr := x.flat.all red
    let xb := !(x.flat.any red)
    let yr := y.flat.all red
    let yb := !(y.flat.any red)
    if xr && yb then return ⟨x,y,.idG (a.p b)⟩
    if xb && yr then return ⟨y,x,.swap a b⟩
    if xr || xb then
      let ⟨v,w,g⟩ ← y.splitBoth c regOf red
      let b := v.reg c regOf
      let d := w.reg c regOf
      let first := (GTree.idG a).both g
      if xr then
        return ⟨.p x v,w,first.thenS (.i (.assoc a b d))⟩
      else
        return ⟨v,.p x w,first.thenS (.hop a b d)⟩
    let ⟨r,s,g⟩ ← x.splitBoth c regOf red
    let a := r.reg c regOf
    let d := s.reg c regOf
    if yr || yb then
      let first := (g.both (.idG b)).thenS (.assoc a d b)
      if yb then return ⟨r,.p s y,first⟩
      return ⟨.p r y,s,(first.s (.p (.idG a) (.swap d b))).s (.i (.assoc a b d))⟩
    let ⟨v,w,h⟩ ← y.splitBoth c regOf red
    let b := v.reg c regOf
    let e := w.reg c regOf
    let second := (g.both h).thenS (.assoc a d (b.p e))
    return ⟨.p r v,.p s w,(second.s (.p (.idG a) (.hop d b e))).s (.i (.assoc a b (d.p e)))⟩
  | _ => none

def Tree.split (c : Cx) (regOf : α → R) (red : α → Bool) (x : Tree α) :
    Option (Cut α) := do
  let a := x.reg c regOf
  if x.flat.all red then return ⟨x,.o,.i (.right a)⟩
  if !(x.flat.any red) then return ⟨.o,x,.i (.left a)⟩
  x.splitBoth c regOf red

/-- Synthesize route to <2 leaves. -/
def Tree.last (c : Cx) (regOf : α → R) : Tree α → Option GTree
  | .o => some (.idG c.o)
  | .l a => some (.idG (regOf a))
  | .p x y => do
    let g ← x.last c regOf
    let h ← y.last c regOf
    if x.size == 0 then return (g.both h).thenS (.left h.g.b)
    if y.size == 0 then return (g.both h).thenS (.right g.g.b)
    none

def Tree.sig (code : α → Nat) : Tree α → Tree Nat := Tree.map code

/-- Synthesize the specified permutation (match unique IDs). -/
def Tree.route? (c : Cx) (regOf : α → R) (code : α → Nat) (x : Tree α) :
    Tree α → Option GTree
  | .p u v => do
    if x.sig code == Tree.sig code (.p u v) then return .idG (x.reg c regOf)
    let red (a : α) := u.flat.any (fun r => code r == code a)
    if let .p y z := x then
      if y.flat.all red && !(z.flat.any red) then
        return .both (← Tree.route? c regOf code y u) (← Tree.route? c regOf code z v)
    let ⟨y,z,g⟩ ← x.split c regOf red
    return g.thenS (.both (← Tree.route? c regOf code y u) (← Tree.route? c regOf code z v))
  | .l a => if (x.sig code).flat == [code a] then x.last c regOf else none
  | .o => if x.size == 0 then x.last c regOf else none

end Script
end

end OAI.NumberTheory.Transcendence.Schanuel.Circuit
