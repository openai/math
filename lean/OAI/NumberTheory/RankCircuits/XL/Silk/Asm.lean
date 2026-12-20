module
public import OAI.NumberTheory.RankCircuits.XL.Silk.Replay

/-!
# Silk prover: clause assembly
-/

public section
namespace OAI.NumberTheory.RankCircuits.XL.Silk.Weave

meta section
open Lean Meta

structure Node where
  i : Nat
  val : Expr
deriving Inhabited

structure El where
  val : Expr
  atom : Node
deriving Inhabited

/-- SAT literal connected to an object-language proposition.
`give`: transport a proof of the literal into the proposition;
`kill`: use a proof of the opposite literal and a proof of the proposition.
Callbacks preserve bvar scope (ambient expressions closed). -/
structure Wire where
  lit : Lit
  type : Expr
  give : Expr → Expr
  kill : Expr → Expr → Expr
deriving Inhabited

def Wire.cast (w : Wire) (type : Expr) (out back : Expr → Expr) : Wire where
  lit := w.lit
  type
  give p := out (w.give p)
  kill p q := w.kill p (back q)

def Wire.convert (w : Wire) (type iffPr : Expr) : Wire :=
  w.cast type
    (mkApp <| mkApp3 (mkConst ``Iff.mp) w.type type iffPr)
    (mkApp <| mkApp3 (mkConst ``Iff.mpr) w.type type iffPr)

def Wire.neg (w : Wire) : Wire where
  lit := w.lit.neg
  type := mkNot w.type
  give p := mkLambda `h .default w.type <| w.kill (p.liftLooseBVars 0 1) (.bvar 0)
  kill p n := mkApp n (w.give p)

inductive Form where
  | add (x y : El)
  | sub (x y : El)
  | mul (x y : El)
  | pow (x : El) (n : Expr)

/-- Extra rule triggers after parsing. -/
structure Queue where
  roots : Array (Node × Node × Wire) := #[] -- prime ideals
  locals : Array (Node × Node × Wire) := #[]
  safes : Array (Node × Wire) := #[]
  inverses : Array (El × El) := #[]
  powers : Array (Node × Expr × Node) := #[]
  forms : Array (El × Form) := #[]
  top : Option Node := none

structure Cache where
  nat : Std.HashMap Expr Expr := {}
  nodes : Std.HashMap Expr Node := {}
  elem : Std.HashMap Expr El := {}
  prop : Std.HashMap Expr Wire := {}
  opaqueTerms : Std.HashMap Expr (List Expr) := {}

structure Layout where
  nodes : Array Expr := #[]
  index : Std.HashMap Expr Nat := {}
  rules : Rules := {}
  queue : Queue := {}

structure Clauses where
  vars : Array Var := #[]
  index : Std.HashMap Var Nat := {}
  clauses : Array Clause := #[]

structure State where
  layout : Layout := {}
  sat : Clauses := {}
  cache : Cache := {}

abbrev Asm := ReaderT Fiber (StateRefT State MetaM)

def State.problem (s : State) (f : Fiber) : Problem where
  toFiber := f
  nodes := s.layout.nodes
  g := .make s.layout.nodes.size
  rules := s.layout.rules
  vars := s.sat.vars
  clauses := s.sat.clauses

def app (name : Name) (args : Array Expr) : Asm Expr :=
  return mkAppN ((← read).atF name) args

@[inline] def modifyLayout (f : Layout → Layout) : Asm Unit :=
  modify fun s => { s with layout := f s.layout }

@[inline] def modifyQueue (f : Queue → Queue) : Asm Unit :=
  modifyLayout fun s => { s with queue := f s.queue }

@[inline] def modifySat (f : Clauses → Clauses) : Asm Unit :=
  modify fun s => { s with sat := f s.sat }

@[inline] def modifyRules (f : Rules → Rules) : Asm Unit :=
  modifyLayout fun s => { s with rules := f s.rules }

@[inline] def modifyCache (f : Cache → Cache) : Asm Unit :=
  modify fun s => { s with cache := f s.cache }

def intern (e : Expr) : Asm (Node × Bool) := do
  if let some i := (← get).layout.index[e]? then return (⟨i,e⟩, false)
  let i := (← get).layout.nodes.size
  if i >= 512 then throwError "silk: node limit (try silk only [...])"
  modifyLayout fun s => { s with index := s.index.insert e i, nodes := s.nodes.push e }
  return (⟨i,e⟩,true)

def node (e : Expr) (init : Node → Asm Unit := fun _ => pure ()) : Asm Node := do
  let (a,new) ← intern e
  if new then init a
  return a

def wire (v : Var) (type : Expr) : Asm (Wire × Bool) := do
  if let some i := (← get).sat.index[v]? then return (mk i,false)
  let i := (← get).sat.vars.size
  modifySat fun s => { s with index := s.index.insert v i, vars := s.vars.push v }
  return (mk i,true)
where
  mk i : Wire := ⟨⟨i,true⟩,type,id,mkApp⟩

def prop (type : Expr) (init : Wire → Asm Unit := fun _ => pure ()) : Asm Wire := do
  let (w,new) ← wire (.prop type) type
  if new then init w
  return w

def triple (a b c : Node) : Asm Wire := do
  let P ← app ``M #[a.val,b.val,c.val]
  return (← wire (.triple ⟨a.i,b.i,c.i⟩) P).1

def emit (body : Array Lit) (make : Array Expr → Expr) : Asm Unit :=
  modifySat fun s => { s with clauses := s.clauses.push { body, make } }

def infer (using_ : Array Wire) (out : Wire) (pf : Expr) : Asm Unit :=
  let body := (using_.map Wire.lit).push out.lit.neg
  emit body fun ps => out.kill ps.back! <|
    mkAppN pf (using_.zipWith Wire.give ps.pop)

def refute (using_ : Array Wire) (pf : Expr) : Asm Unit :=
  emit (using_.map Wire.lit) fun ps => mkAppN pf (using_.zipWith Wire.give ps)

def assert (w : Wire) (pf : Expr) : Asm Unit :=
  emit #[w.lit.neg] fun ps => w.kill ps[0]! pf

def project (src dest : Wire) (idx : Nat) (typeName : Name) : Asm Unit :=
  emit #[src.lit, dest.lit.neg] fun ps =>
    dest.kill ps[1]! (mkProj typeName idx (src.give ps[0]!))

end
end OAI.NumberTheory.RankCircuits.XL.Silk.Weave
