import OAI.Tactic.MonoidalDiagram.Parsing

/-!
The history of a diagram rewrite determines a proof term. Identity morphisms match wire labels at
subdiagram boundaries.
-/

namespace OAI.Tactic.MonoidalDiagram.Engine

open Lean Meta _root_.CategoryTheory Category MonoidalCategory

abbrev Tags := Std.HashMap (Bool × Pin) Nat

def tagSrc (t : Tags) (p : Pin) := t[(false, p)]!

def tagDst (t : Tags) (p : Pin) := t[(true, p)]!

def tagsOK (t : Tags) (n : Net) : Bool := Id.run do
  let mut seen : Std.HashSet Nat := {}
  for e in n.edges do
    let a := tagSrc t e.src
    let b := tagDst t e.dst
    if seen.contains a || seen.contains b then return false
    seen := (seen.insert a).insert b
  return true

def tags (ns : Array Net) : Tags × Array Expr := Id.run do
  let es := (ns.flatMap (·.edges)).toList.eraseDups
  let mut t : Tags := {}
  for e in es do
    for k in [(false,e.src),(true,e.dst)] do
      if !t.contains k then t := t.insert k t.size

  for e in es do
    let a := tagSrc t e.src
    let b := tagDst t e.dst
    if a != b then
      let t' := t.map fun _ v => if v == b then a else v
      if ns.all (tagsOK t') then t := t'
  let mut col := #[]
  let mut compact : Std.HashMap Nat Nat := {}
  for n in ns do
    for e in n.edges do
      for a in [tagSrc t e.src, tagDst t e.dst] do
        if !compact.contains a then
          compact := compact.insert a col.size
          col := col.push (n.color e.src)
  return (t.map (fun _ v => compact[v]!), col)

def num := mkRawNatLit

def mkEqReflExpr (α x : Expr) := mkApp2 (mkConst ``Eq.refl [.succ .zero]) α x

def zeroRefl := mkEqReflExpr (mkConst ``Nat) (num 0)

def table (u : Level) (α : Expr) (xs : Array Expr) : Expr := go xs.size xs 0
where
  go : Nat → Array Expr → Nat → Expr
    | 0, _, _ => panic! "empty table"
    | n+1, xs, base =>
        if xs.size ≤ 1 then
          mkApp2 (mkConst ``tableLeaf [u]) α xs[0]!
        else
          let k := xs.size / 2
          mkApp4 (mkConst ``tableNode [u]) α (num (base+k-1))
            (go n (xs.extract 0 k) base)
            (go n (xs.extract k xs.size) (base+k))

def Env.mkCategoryOp (w : Env) (n : Name) :=
  mkApp4 (mkConst n w.levels) w.C w.cat w.monoidal w.symmetric

def Env.unit (w : Env) :=
  let struct := mkApp3 (mkConst ``MonoidalCategory.toMonoidalCategoryStruct w.levels)
    w.C w.cat w.monoidal
  mkApp3 (mkConst ``tensorUnit w.levels) w.C w.cat struct

structure Palette extends Env where
  tags : Tags
  count : Nat
  colors : Expr
  wireModel : Expr

def palette (w : Env) (t : Tags) (colors : Array Expr) : Palette :=
  let ct := colors.size
  let table := table w.u w.C (if ct == 0 then #[w.unit] else colors)
  let frame := mkApp2 (w.mkCategoryOp ``WireModel.ofLabels) table (num ct)
  ⟨w, t, ct, table, frame⟩

def Palette.op (p : Palette) (n : Name) := mkApp (p.mkCategoryOp n) p.wireModel

structure Port where
  mask : Nat
  rep : Expr
  deriving Inhabited

def Port.maskExpr (x : Port) := num x.mask

namespace Palette

def leaf (p : Palette) (i : Nat) : Port :=
  ⟨1 <<< i, mkApp4 (p.mkCategoryOp ``wire) p.colors (num p.count) (num i)
    (mkEqReflExpr (mkConst ``Bool) (mkConst ``Bool.true))⟩

def nil (p : Palette) : Port := ⟨0,p.op ``unitWireIso⟩

def tensorPort (p : Palette) (x y : Port) : Port :=
  ⟨x.mask ||| y.mask, mkAppN (p.op ``tensorOfDisjoint) #[x.maskExpr,y.maskExpr,x.rep,y.rep,zeroRefl]⟩

def port (p : Palette) (s : Shape) (ts : Array Nat) : Port :=
  match s with
  | .nil => p.nil
  | .leaf _ => p.leaf ts[0]!
  | .pair l r =>
    p.tensorPort (p.port l (ts.extract 0 l.arity)) (p.port r (ts.extract l.arity ts.size))

def obj (p : Palette) (x : Port) : Expr := mkApp2 (p.op ``WireIso.obj) x.maskExpr x.rep

end Palette

structure EventData where
  src : Port
  dst : Port
  atom : Expr
  deriving Inhabited

inductive EventKey where
  | box (id : Nat)
  | dummy (src dst : Nat)
  deriving BEq, Hashable

structure Catalog where
  index : Std.HashMap EventKey Nat := {}
  items : Array EventData := #[]

def Catalog.add (c : Catalog) (k : EventKey) (item : EventData) : Catalog :=
  if c.index.contains k then c else
  ⟨c.index.insert k c.items.size, c.items.push item⟩

def catalog (p : Palette) (ns : Array Net) : Catalog := Id.run do
  let mut c := {}
  for n in ns do
    for b in n.boxes do
      if !(Catalog.index c).contains (.box b.id) then
        let src := p.port b.dom ((pins b.dom b.id).map (tagDst p.tags))
        let dst := p.port b.cod ((pins b.cod b.id).map (tagSrc p.tags))
        c := c.add (.box b.id) ⟨src, dst, b.term⟩
    for e in n.edges do
      let a := tagSrc p.tags e.src
      let b := tagDst p.tags e.dst
      if a != b && !c.index.contains (.dummy a b) then
        let x := p.leaf a
        c := c.add (.dummy a b) ⟨x, p.leaf b, p.mkId (p.obj x)⟩
  return c

def mkEventFamily (p : Palette) (c : Catalog) : Expr :=
  if c.items.isEmpty then p.op ``emptyEvents
  else
    let vals := c.items.map fun i =>
      mkAppN (p.op ``Event.mk) #[i.src.maskExpr,i.dst.maskExpr,i.src.rep,i.dst.rep,i.atom]
    mkApp (p.op ``EventFamily.mk)
      (table (.max p.u p.v) (p.op ``Event) vals)

structure ProofBuilder extends Palette where
  catalog : Catalog
  events : Expr

def mkProofBuilder (w : Env) (ns : Array Net) : MetaM ProofBuilder := do
  let (t, colors) := tags ns
  if colors.size > 4096 then throwError "too many wire tags"
  let p := palette w t colors
  let c := catalog p ns
  if c.items.size > 4096 then throwError "too many events"
  return ⟨p, c, mkEventFamily p c⟩

structure Derivation where
  src : Port
  dst : Port
  usage : Usage
  certificate : Expr

def mkUsage (q : Usage) := mkApp3 (mkConst ``Usage.mk) (num q.events) (num q.inputs) (num q.outputs)

def Derivation.usageExpr (p : Derivation) := mkUsage p.usage

def Derivation.args (p : Derivation) := #[p.src.maskExpr,p.dst.maskExpr,p.src.rep,p.dst.rep,p.usageExpr,p.certificate]

def Port.pairing (x y : Port) := mkApp3 (mkConst ``disjointUnionOfMasks) x.maskExpr y.maskExpr zeroRefl

namespace ProofBuilder

def call (k : ProofBuilder) (name : Name) (args : Array Expr) :=
  mkAppN (mkApp (k.op name) k.events) args

def hom (k : ProofBuilder) (p : Derivation) := k.call ``Certificate.hom p.args

def idProof (k : ProofBuilder) (x : Port) : Derivation :=
  ⟨x,x,.nil,k.call ``Certificate.refl #[x.maskExpr,x.rep]⟩

def structuralIso (back : Bool) (x y : Port) (e : Expr) : Derivation :=
  if back then ⟨y, x, .nil, e⟩ else ⟨x, y, .nil, e⟩

def leftUnitor (k : ProofBuilder) (back : Bool) (x : Port) : Derivation :=
  structuralIso back (k.tensorPort k.nil x) x
    (k.call (if back then ``Certificate.leftUnitorInv else ``Certificate.leftUnitor) #[x.maskExpr,x.rep])

def rightUnitor (k : ProofBuilder) (back : Bool) (x : Port) : Derivation :=
  structuralIso back (k.tensorPort x k.nil) x
    (k.call (if back then ``Certificate.rightUnitorInv else ``Certificate.rightUnitor) #[x.maskExpr,x.rep])

def braiding (k : ProofBuilder) (back : Bool) (x y : Port) : Derivation :=
  structuralIso back (k.tensorPort x y) (k.tensorPort y x)
    (k.call (if back then ``Certificate.braidingInv else ``Certificate.braiding)
      #[x.maskExpr,y.maskExpr,x.rep,y.rep,zeroRefl])

def associator (k : ProofBuilder) (back : Bool) (x y z : Port) : Derivation :=
  let xy := k.tensorPort x y
  let yz := k.tensorPort y z
  let lhs := k.tensorPort xy z
  structuralIso back lhs (k.tensorPort x yz)
    (k.call (if back then ``Certificate.associatorInv else ``Certificate.associator)
      #[x.maskExpr,y.maskExpr,z.maskExpr,xy.maskExpr,yz.maskExpr,lhs.maskExpr,
        x.pairing y, xy.pairing z, y.pairing z, x.pairing yz,
        x.rep, y.rep, z.rep])

def eventUsage (k : ProofBuilder) (i : Nat) : Usage :=
  let a := k.catalog.items[i]!
  ⟨1 <<< i, a.src.mask, a.dst.mask⟩

def atom (k : ProofBuilder) (key : EventKey) : Derivation :=
  let i := k.catalog.index[key]!
  let a := k.catalog.items[i]!
  ⟨a.src,a.dst,k.eventUsage i,k.call ``Certificate.atom #[num i]⟩

def comp (k : ProofBuilder) (p q : Derivation) : Derivation :=
  ⟨p.src,q.dst,p.usage.add q.usage,k.call ``Certificate.comp
    #[p.src.maskExpr,p.dst.maskExpr,q.dst.maskExpr,p.src.rep,p.dst.rep,q.dst.rep,
      p.usageExpr, q.usageExpr, p.certificate, q.certificate, zeroRefl]⟩

def tensor (k : ProofBuilder) (p q : Derivation) : Derivation :=
  ⟨k.tensorPort p.src q.src,k.tensorPort p.dst q.dst,p.usage.add q.usage,k.call ``Certificate.tensor
    #[p.src.maskExpr,p.dst.maskExpr,q.src.maskExpr,q.dst.maskExpr,p.src.rep,p.dst.rep,q.src.rep,q.dst.rep,
      p.usageExpr, q.usageExpr, p.certificate, q.certificate, zeroRefl, zeroRefl, zeroRefl, zeroRefl]⟩

def whiskerRight (k : ProofBuilder) (p : Derivation) (x : Port) : Derivation :=
  ⟨k.tensorPort p.src x,k.tensorPort p.dst x,p.usage,k.call ``Certificate.whiskerRight
    #[p.src.maskExpr,p.dst.maskExpr,x.maskExpr,p.src.rep,p.dst.rep,p.usageExpr,p.certificate,x.rep,zeroRefl,zeroRefl,zeroRefl]⟩

def whiskerLeft (k : ProofBuilder) (p : Derivation) (x : Port) : Derivation :=
  ⟨k.tensorPort x p.src,k.tensorPort x p.dst,p.usage,k.call ``Certificate.whiskerLeft
    #[p.src.maskExpr,p.dst.maskExpr,x.maskExpr,p.src.rep,p.dst.rep,p.usageExpr,p.certificate,x.rep,zeroRefl,zeroRefl,zeroRefl]⟩

def adjust (k : ProofBuilder) (p : Derivation) (target pf : Expr) : Derivation :=
  { p with certificate := k.call ``Certificate.adjust (p.args ++ #[target,pf]) }

def relabel (k : ProofBuilder) (s : Shape) (xs ys : Array Nat) : Derivation :=
  if xs == ys then k.idProof (k.port s xs) else
    match s with
    | .nil => k.idProof k.nil
    | .leaf _ => k.atom (.dummy xs[0]! ys[0]!)
    | .pair a b =>
      let p := k.relabel a (xs.extract 0 a.arity) (ys.extract 0 a.arity)
      let q := k.relabel b (xs.extract a.arity xs.size) (ys.extract a.arity ys.size)
      let r := k.tensor p q
      k.adjust r (k.mkId (k.obj r.src))
        (mkAppN (mkConst ``id_tensorHom_id k.levels)
          #[k.C,k.cat,k.monoidal,k.obj p.src,k.obj q.src])

def adjustId (k : ProofBuilder) (r p : Derivation) (lemmaName : Name) : Derivation :=
  k.adjust r (k.hom p)
    (mkAppN (mkConst lemmaName k.levels)
      #[k.C,k.cat,k.obj p.src,k.obj p.dst,k.hom p])

def boxDerivation (k : ProofBuilder) (id : Nat) (s : Shape) (ts : Array Nat) : Derivation :=
  let p := k.atom (.box id)
  let target := (pins s id).map (tagDst k.tags)
  if ts == target then p
  else k.adjustId (k.comp (k.relabel s ts target) p) p ``Category.id_comp

def layout (k : ProofBuilder) (ids : Array Nat) (l : Layout) (ts : Array Nat) :
    StateM Nat (Derivation × Array Nat) := do
  match l with
  | .atom s t _ =>
    let id := ids[← get]!
    modify (· + 1)
    return (k.boxDerivation id s ts, (pins t id).map (tagSrc k.tags))
  | .refl x => return (k.idProof (k.port x ts), ts)
  | .leftUnitor back x => return (k.leftUnitor back (k.port x ts), ts)
  | .rightUnitor back x => return (k.rightUnitor back (k.port x ts), ts)
  | .associator back x y z =>
    let i := x.arity
    let j := i + y.arity
    return (k.associator back (k.port x (ts.extract 0 i))
      (k.port y (ts.extract i j)) (k.port z (ts.extract j ts.size)), ts)

  | .braiding back x y =>
    let i := (if back then y else x).arity
    let u := ts.extract 0 i
    let v := ts.extract i ts.size
    return (k.braiding back (k.port x (if back then v else u))
      (k.port y (if back then u else v)), v ++ u)
  | .comp f g =>
    let (p, u) ← k.layout ids f ts
    let (q, v) ← k.layout ids g u
    return (k.comp p q, v)
  | .tensor f g =>
    let i := (src f).arity
    let (p, u) ← k.layout ids f (ts.extract 0 i)
    let (q, v) ← k.layout ids g (ts.extract i ts.size)
    return (k.tensor p q, u ++ v)
  | .whiskerRight f x =>
    let i := (src f).arity
    let (p, u) ← k.layout ids f (ts.extract 0 i)
    let v := ts.extract i ts.size
    return (k.whiskerRight p (k.port x v), u ++ v)
  | .whiskerLeft x f =>
    let i := x.arity
    let u := ts.extract 0 i
    let (p, v) ← k.layout ids f (ts.extract i ts.size)
    return (k.whiskerLeft p (k.port x u), u ++ v)

def patch (k : ProofBuilder) (t : Patch) : Derivation :=
  let ts := t.inputs.map (tagSrc k.tags)
  let (p, us) := (k.layout t.ids t.diagram.layout ts).run' 0
  let target := t.outputs.map (tagDst k.tags)
  if us == target then p
  else k.adjustId (k.comp p (k.relabel t.diagram.net.cod us target)) p ``Category.comp_id

structure Route where
  endMask : Nat
  usage : Usage
  reachabilityProof : Expr

def route (k : ProofBuilder) (start : Nat) (events : Array Nat) : MetaM Route := do
  let mut face := start
  let mut todo := events
  let mut steps := []
  for _ in [:events.size] do
    let ready i :=
      let pay := k.eventUsage i
      (face &&& pay.inputs) == pay.inputs && (face &&& pay.outputs) == 0
    let some i := todo.find? ready |
      throwError "monoidal_diagram: internal: no event ready"
    let r := face ^^^ (k.eventUsage i).inputs
    steps := (i, r) :: steps
    face := r ||| (k.eventUsage i).outputs
    todo := todo.filter (· != i)
  let mut tail := k.call ``reachable_self #[num face]
  let mut fee := Usage.nil
  for (i,r) in steps do
    let t := k.eventUsage i
    tail := k.call ``reachable_of_step #[num i,num t.inputs,num t.outputs,num r,num face,
      mkUsage fee,mkEqReflExpr (mkConst ``Usage) (mkUsage t),zeroRefl,zeroRefl,zeroRefl,tail]
    fee := t.add fee
  return ⟨face, fee, tail⟩

def preEvents (k : ProofBuilder) (n : Net) (p : Patch) : Array Nat := Id.run do
  let pre := ancestors n p.inputs
  let mut result := (n.ids.filter (pre.contains ·)).map fun i => k.catalog.index[EventKey.box i]!
  for e in n.edges do
    if pre.contains e.dst.id then
      let a := tagSrc k.tags e.src
      let b := tagDst k.tags e.dst
      if a != b then result := result.push k.catalog.index[EventKey.dummy a b]!
  return result

def edit (k : ProofBuilder) (n : Net) (p : Derivation) (e : Edit) : MetaM Derivation := do
  let a := k.patch e.old
  let b := k.patch e.new
  let pre ← k.route p.src.mask (k.preEvents n e.old)
  let postMask := p.usage.events ^^^ pre.usage.events ^^^ a.usage.events
  let postEvents := (Array.range k.catalog.items.size).filter postMask.testBit
  let r := pre.endMask ^^^ a.src.mask
  let post ← k.route (a.dst.mask ||| r) postEvents
  if post.endMask != p.dst.mask then throwError "monoidal_diagram: internal: context mismatch"
  return { p with
    usage := pre.usage.add (b.usage.add post.usage)
    certificate := k.call ``replaceSubdiagram
      #[p.src.maskExpr,p.dst.maskExpr,a.src.maskExpr,a.dst.maskExpr,num r,
        p.src.rep, p.dst.rep, a.src.rep, a.dst.rep,
        mkUsage pre.usage, mkUsage post.usage, a.usageExpr, b.usageExpr,
        p.certificate, a.certificate, b.certificate, e.proof,
        zeroRefl, zeroRefl, pre.reachabilityProof, post.reachabilityProof, zeroRefl, zeroRefl, zeroRefl, zeroRefl, zeroRefl, zeroRefl] }

def history (k : ProofBuilder) (h : History) : MetaM Derivation := do
  let mut p := k.patch h.start
  let mut n := h.first
  for e in h.edits do
    p ← k.edit n p e
    n := e.after
  return p

end ProofBuilder

def emit (w : Env) (l r : History) : MetaM Expr := do
  let k ← mkProofBuilder w (l.nets ++ r.nets)
  let p ← k.history l
  let q ← k.history r
  return k.call ``Certificate.hom_eq (p.args.push q.certificate)

end OAI.Tactic.MonoidalDiagram.Engine
