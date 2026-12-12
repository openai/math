import OAI.Tactic.MonoidalDiagram.Certificate

/-!
Expressions built from tensors, composition and coherence isomorphisms are read as wiring diagrams.
-/

namespace OAI.Tactic.MonoidalDiagram.Engine

open Lean Meta _root_.CategoryTheory Category MonoidalCategory

structure Config where

  steps : Nat := 32

  full : Bool := false

  view : Bool := true

  check : Bool := false

  ho : Bool := false
  deriving Inhabited

structure Env where
  cfg : Config
  v : Level
  u : Level
  C : Expr
  cat : Expr
  monoidal : Expr
  symmetric : Expr
  quiver : Expr
  deriving Inhabited

def Env.levels (w : Env) := [w.v, w.u]

def Env.catStruct (w : Env) :=
  mkApp2 (mkConst ``Category.toCategoryStruct w.levels) w.C w.cat

def Env.mkId (w : Env) (x : Expr) :=
  mkApp3 (mkConst ``CategoryStruct.id w.levels) w.C w.catStruct x

def Env.atomEq (w : Env) (x y : Expr) : MetaM Bool :=
  withTransparency (if w.cfg.full then .default else .instances) <|
    isDefEq x y

def isDefEqDefault (x y : Expr) : MetaM Bool :=
  withTransparency .default <| isDefEq x y

structure HomEquality where
  v : Level
  u : Level
  C : Expr
  quiver : Expr
  dom : Expr
  cod : Expr
  lhs : Expr
  rhs : Expr

def readHomEquality (t : Expr) : MetaM HomEquality := withTransparency .default do
  let some (α, lhs, rhs) := (← whnf t).eq? | throwError "expected equality of arrows"
  let some h ← whnfUntil α ``Quiver.Hom |
    throwError "monoidal_diagram: expected the type to be written as X ⟶ Y, got{indentExpr α}"
  let [v,u] := h.getAppFn.constLevels! | throwError "unexpected universe parameters"
  let #[C,quiv,x,y] := h.getAppArgs | throwError "unexpected hom"
  return {v, u, C, quiver := quiv, dom := x, cod := y, lhs, rhs}

def mkEnv (cfg : Config) (t : HomEquality) : MetaM Env := withTransparency .default do
  let C := t.C
  let us := [t.v, t.u]
  let cat ← synthInstance (mkApp (mkConst ``Category us) C)
  let mon ← synthInstance (mkApp2 (mkConst ``MonoidalCategory us) C cat)
  let sym ← synthInstance (mkApp3 (mkConst ``SymmetricCategory us) C cat mon)
  let struct := mkApp2 (mkConst ``Category.toCategoryStruct us) C cat
  let quiv := mkApp2 (mkConst ``CategoryStruct.toQuiver us) C struct
  unless ← isDefEqDefault quiv t.quiver do
    throwError "monoidal_diagram: category instance mismatch"
  return {cfg, v := t.v, u := t.u, C, cat, monoidal := mon, symmetric := sym, quiver := quiv}

inductive TensorTree (α : Type) where
  | nil
  | leaf (a : α)
  | pair (l r : TensorTree α)
  deriving Inhabited, BEq

abbrev Shape := TensorTree Expr

namespace TensorTree

variable {α : Type}

def leaves : TensorTree α → Array α
  | .nil => #[]
  | .leaf a => #[a]
  | .pair l r => l.leaves ++ r.leaves

def arity (s : TensorTree α) := s.leaves.size

instance : ToMessageData Shape := ⟨go⟩
where
  go : Shape → MessageData
    | .nil => "1"
    | .leaf e => m!"[{e}]"
    | .pair l r => m!"({go l} ⊗ {go r})"

end TensorTree

def shapeEq : Shape → Shape → MetaM Bool
  | .nil, .nil => pure true
  | .leaf x, .leaf y => isDefEqDefault x y
  | .pair l r, .pair l' r' => do
    unless ← shapeEq l l' do return false
    shapeEq r r'
  | _, _ => pure false

def verifyShape (x y : Shape) : MetaM Unit := do
  unless ← shapeEq x y do
    throwError "monoidal_diagram: incompatible object views{indentD (toMessageData x)}\nand{indentD (toMessageData y)}\nShow tensor notation explicitly."

private abbrev ShapeM := StateT (Std.HashMap Expr Shape) MetaM

def readShape (cfg : Config) : Expr → ShapeM Shape :=
  go 1024
where
  wh (e : Expr) : MetaM Expr :=
    withTransparency (if cfg.view then .default else .instances) <|
      whnfHeadPred e fun y =>
        return !(y.isAppOfArity ``tensorUnit 3 || y.isAppOfArity ``tensorObj 5)
  go : Nat → Expr → ShapeM Shape
    | 0, _ => throwError "object tree too deep"
    | n+1, e =>
        monadMap (m := MetaM) withIncRecDepth do
          if let some s := (← get)[e]? then return s
          let x ← wh e
          let ho := cfg.ho && x.isAppOfArity `OAI.CategoryTheory.DG.Ho.of 4
          let y ← if ho then wh x.appArg! else pure x
          let obj (a : Expr) := if ho then mkApp x.appFn! a else a
          let r ←
            if y.isAppOfArity ``tensorUnit 3 then pure TensorTree.nil
            else if y.isAppOfArity ``tensorObj 5 then do
              pure (.pair (← go n (obj y.appFn!.appArg!)) (← go n (obj y.appArg!)))
            else pure (.leaf e)
          modify (·.insert e r)
          return r

inductive Term (α : Type) where
  | atom (s t : α) (e : Expr)
  | refl (s : α)
  | associator (back : Bool) (x y z : α)
  | leftUnitor (back : Bool) (x : α)
  | rightUnitor (back : Bool) (x : α)
  | braiding (back : Bool) (x y : α)
  | comp (f g : Term α)
  | tensor (f g : Term α)
  | whiskerRight (f : Term α) (x : α)
  | whiskerLeft (x : α) (f : Term α)
  deriving Inhabited

def Term.atoms {α} : Term α → Array Expr
  | .atom _ _ e => #[e]
  | .comp f g | .tensor f g => f.atoms ++ g.atoms
  | .whiskerRight f _ | .whiskerLeft _ f => f.atoms
  | _ => #[]

def Term.mapM {α β} {m : Type → Type} [Monad m] (h : α → m β) : Term α → m (Term β)
  | .atom s t e => return .atom (← h s) (← h t) e
  | .refl x => return .refl (← h x)
  | .associator b x y z => return .associator b (← h x) (← h y) (← h z)
  | .leftUnitor b x => return .leftUnitor b (← h x)
  | .rightUnitor b x => return .rightUnitor b (← h x)
  | .braiding b x y => return .braiding b (← h x) (← h y)
  | .comp f g => return .comp (← f.mapM h) (← g.mapM h)
  | .tensor f g => return .tensor (← f.mapM h) (← g.mapM h)
  | .whiskerRight f x => return .whiskerRight (← f.mapM h) (← h x)
  | .whiskerLeft x f => return .whiskerLeft (← h x) (← f.mapM h)

abbrev RawTerm := Term Expr

abbrev Layout := Term Shape

private def whnfNoProj (e : Expr) : MetaM Expr :=
  withConfig (fun c => { c with zeta := true, zetaDelta := false, proj := .no }) <| whnfCore e

private def isoHeads : List Name :=
  [``Iso.trans, ``Iso.symm, ``Iso.refl, ``tensorIso, ``whiskerLeftIso, ``whiskerRightIso]

private abbrev Reader := Expr → Expr → Expr → MetaM RawTerm

private def readOne (readTerm : Reader) (e s t : Expr) : MetaM RawTerm := withIncRecDepth do
  let f ← whnfNoProj e
  if f.isAppOfArity ``CategoryStruct.comp 7 then
    let a := f.getAppArgs
    return .comp (← readTerm a[5]! a[2]! a[3]!) (← readTerm a[6]! a[3]! a[4]!)
  if f.isAppOfArity ``CategoryStruct.id 3 then return .refl f.appArg!
  if f.isAppOfArity ``tensorHom 9 then
    let a := f.getAppArgs
    return .tensor (← readTerm a[7]! a[3]! a[4]!) (← readTerm a[8]! a[5]! a[6]!)
  if f.isAppOfArity ``whiskerRight 7 then
    let a := f.getAppArgs
    return .whiskerRight (← readTerm a[5]! a[3]! a[4]!) a[6]!
  if f.isAppOfArity ``whiskerLeft 7 then
    let a := f.getAppArgs
    return .whiskerLeft a[3]! (← readTerm a[6]! a[4]! a[5]!)

  if f.isAppOfArity ``Iso.hom 5 || f.isAppOfArity ``Iso.inv 5 then
    let back := f.isAppOf ``Iso.inv
    let i ← whnfNoProj f.appArg!
    if i.isAppOfArity ``associator 6 then
      let a := i.getAppArgs
      return .associator back a[3]! a[4]! a[5]!
    if i.isAppOfArity ``leftUnitor 4 then return .leftUnitor back i.appArg!
    if i.isAppOfArity ``rightUnitor 4 then return .rightUnitor back i.appArg!
    if i.isAppOfArity ``BraidedCategory.braiding 6 then
      return .braiding back i.appFn!.appArg! i.appArg!
    if isoHeads.any fun n => i.isAppOf n then
      if let some k ← withTransparency .all <| whnfUntil i ``Iso.mk then
        let a := k.getAppArgs
        if let some g := a[if back then 5 else 4]? then return ← readTerm g s t
  if f.isAppOfArity ``tensorμ 8 || f.isAppOfArity ``tensorδ 8 then
    return ← readTerm (← withTransparency .all <| unfoldDefinition f) s t
  return .atom s t e

def readTerm : Reader := go 1024
where
  go : Nat → Reader
    | 0, _, _, _ => throwError "arrow tree too deep"
    | n+1, e, s, t => readOne (go n) e s t

structure Box where
  id : Nat
  dom : Shape
  cod : Shape
  term : Expr
  deriving Inhabited

structure Pin where
  id : Nat
  port : Nat
  deriving Inhabited, BEq, Hashable, Repr

instance : ToMessageData Pin := ⟨fun p => m!"{p.id}.{p.port}"⟩

structure Edge where
  src : Pin
  dst : Pin
  deriving Inhabited, BEq, Hashable, Repr

def pins (s : Shape) (id : Nat) := (Array.range s.arity).map (Pin.mk id)

structure Net where
  dom : Shape
  cod : Shape
  boxes : Array Box
  edges : Array Edge
  deriving Inhabited

namespace Net

def ids (n : Net) := n.boxes.map (·.id)

def box (n : Net) (id : Nat) : Box :=
  (n.boxes.find? (·.id == id)).get!

def outputs (n : Net) (id : Nat) : Shape :=
  if id == 0 then n.dom else (n.box id).cod

def inputs (n : Net) (id : Nat) : Shape :=
  if id == 0 then n.cod else (n.box id).dom

def dest (n : Net) (p : Pin) : Pin :=
  (n.edges.find? (·.src == p)).get!.dst

def source (n : Net) (p : Pin) : Pin :=
  (n.edges.find? (·.dst == p)).get!.src

def color (n : Net) (p : Pin) : Expr :=
  (n.outputs p.id).leaves[p.port]!

def message (n : Net) : MessageData :=
  let row id :=
    let fromPins := (pins (n.inputs id) id).map n.source
    m!"  {id}({MessageData.joinSep (fromPins.toList.map toMessageData) ", "})"
  .joinSep ([m!"  0 provides inputs {n.dom}"] ++ n.boxes.toList.map
    (fun b => m!"{row b.id}: {b.term}") ++ [m!"{row 0}: output {n.cod}"]) "\n"

instance : ToMessageData Net := ⟨message⟩

end Net

structure Diagram where
  layout : Layout
  net : Net
  deriving Inhabited

def src : Layout → Shape
  | .atom s _ _ | .refl s => s
  | .associator false x y z => .pair (.pair x y) z
  | .associator true x y z => .pair x (.pair y z)
  | .leftUnitor false x => .pair .nil x
  | .rightUnitor false x => .pair x .nil
  | .leftUnitor true x | .rightUnitor true x => x
  | .braiding false x y => .pair x y
  | .braiding true x y => .pair y x
  | .comp f _ => src f
  | .tensor f g => .pair (src f) (src g)
  | .whiskerRight f x => .pair (src f) x
  | .whiskerLeft x f => .pair x (src f)

def dst : Layout → Shape
  | .atom _ t _ | .refl t => t
  | .associator false x y z => .pair x (.pair y z)
  | .associator true x y z => .pair (.pair x y) z
  | .leftUnitor true x => .pair .nil x
  | .rightUnitor true x => .pair x .nil
  | .leftUnitor false x | .rightUnitor false x => x
  | .braiding true x y => .pair x y

  | .braiding false x y => .pair y x
  | .comp _ g => dst g
  | .tensor f g => .pair (dst f) (dst g)
  | .whiskerRight f x => .pair (dst f) x
  | .whiskerLeft x f => .pair x (dst f)

def drawing (l : Layout) (ps : Array Pin) : StateT Net MetaM (Array Pin) := do
  match l with
  | .atom s t e =>
    let n ← get
    let id := n.boxes.size+1
    let edges := n.edges ++ Array.zipWith Edge.mk ps (pins s id)
    set {n with boxes := n.boxes.push ⟨id, s, t, e⟩, edges}
    return pins t id
  | .braiding b x y =>
    let k := (if b then y else x).arity
    return ps.extract k ps.size ++ ps.extract 0 k
  | .comp f g =>
    verifyShape (dst f) (src g)
    drawing g (← drawing f ps)
  | .tensor f g =>
    let k := (src f).arity
    return (← drawing f (ps.extract 0 k)) ++ (← drawing g (ps.extract k ps.size))
  | .whiskerRight f _ =>
    let k := (src f).arity
    return (← drawing f (ps.extract 0 k)) ++ ps.extract k ps.size
  | .whiskerLeft x f =>
    let k := x.arity
    return ps.extract 0 k ++ (← drawing f (ps.extract k ps.size))
  | _ => return ps

def draw (cfg : Config) (e s t : Expr) : MetaM Diagram := do
  let raw ← readTerm e s t
  let l ← (raw.mapM (readShape cfg)).run' {}
  let n : Net := ⟨src l,dst l,#[],#[]⟩
  let (ps, n) ← drawing l (pins n.dom 0) n
  return ⟨l, {n with edges := n.edges ++ Array.zipWith Edge.mk ps (pins n.cod 0)}⟩

/-- A diagram embedded in a larger graph. -/
structure Patch where
  diagram : Diagram
  ids : Array Nat
  inputs : Array Pin
  outputs : Array Pin
  deriving Inhabited

namespace Patch

def initial (dg : Diagram) : Patch :=
  ⟨dg, dg.net.ids, pins dg.net.dom 0, pins dg.net.cod 0⟩

def sendSrc (p : Patch) (a : Pin) : Pin :=
  if a.id == 0 then p.inputs[a.port]! else ⟨p.ids[a.id-1]!, a.port⟩

def sendDst (p : Patch) (a : Pin) : Pin :=
  if a.id == 0 then p.outputs[a.port]! else ⟨p.ids[a.id-1]!, a.port⟩

def edges (p : Patch) : Array Edge :=
  p.diagram.net.edges.map fun e => ⟨p.sendSrc e.src, p.sendDst e.dst⟩

def boxes (p : Patch) : Array Box :=
  p.diagram.net.boxes.map fun b => { b with id := p.ids[b.id-1]! }

end Patch

structure Edit where
  old : Patch
  new : Patch
  proof : Expr
  after : Net
  deriving Inhabited

structure History where
  start : Patch
  first : Net
  edits : Array Edit
  deriving Inhabited

def History.single (d : Diagram) : History := ⟨.initial d,d.net,#[]⟩

namespace History

def last (h : History) : Net :=
  if let some e := h.edits.back? then e.after else h.first

def nets (h : History) : Array Net := #[h.first] ++ h.edits.map (·.after)

def boxes (h : History) : Array Box :=
  h.edits.foldl (fun bs e => bs ++ e.new.boxes) h.first.boxes

def maxId (h : History) := h.boxes.foldl (fun i b => max i b.id) 0

def step (h : History) (old : Patch) (rhs : Diagram) (proof : Expr) : History :=
  let new : Patch :=
    ⟨rhs, rhs.net.ids.map (· + h.maxId), old.inputs, old.outputs⟩
  let touched := old.edges
  let n := h.last
  let after : Net := {
    n with
    boxes := n.boxes.filter (!old.ids.contains ·.id) ++ new.boxes
    edges := n.edges.filter (!touched.contains ·) ++ new.edges
  }
  { h with edits := h.edits.push ⟨old, new, proof, after⟩ }

def rename (h : History) (f : Nat → Nat) : History :=
  let pin := fun p : Pin => { p with id := f p.id }
  let net := fun n : Net => { n with
    boxes := n.boxes.map fun b => { b with id := f b.id }
    edges := n.edges.map fun e => ⟨pin e.src, pin e.dst⟩ }
  let patch := fun p : Patch => { p with
    ids := p.ids.map f
    inputs := p.inputs.map pin
    outputs := p.outputs.map pin }
  ⟨patch h.start,net h.first, h.edits.map fun e =>
    ⟨patch e.old, patch e.new, e.proof, net e.after⟩⟩

end History

def ancestors (n : Net) (ins : Array Pin) : Array Nat := Id.run do
  let mut ids := (ins.map (·.id)).filter (· != 0)
  for _ in [:n.boxes.size] do
    let prev := ids.size
    for e in n.edges do
      if ids.contains e.dst.id && e.src.id != 0 && !ids.contains e.src.id then
        ids := ids.push e.src.id
    if ids.size == prev then break
  return ids

def Patch.convex (p : Patch) (n : Net) : Bool :=
  let pre := ancestors n p.inputs
  p.ids.all (!pre.contains ·) && p.outputs.all (!pre.contains ·.id)

end OAI.Tactic.MonoidalDiagram.Engine
