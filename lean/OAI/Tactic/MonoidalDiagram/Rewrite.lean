import OAI.Tactic.MonoidalDiagram.Reconstruction

/-!
The `monoidal_diagram` and `monoidal_diagram_light` tactics match wiring diagrams and apply rewrite lemmas inside convex subdiagrams.
-/

/-! ## Symmetric monoidal rewriting -/

namespace OAI.Tactic.MonoidalDiagram.Engine

open Lean Meta _root_.CategoryTheory Category MonoidalCategory

abbrev BoxPairs := Array (Nat × Nat)

def boxEq (w : Env) (a b : Box) : MetaM Bool := do
  if !(← shapeEq a.dom b.dom) || !(← shapeEq a.cod b.cod) then return false
  w.atomEq a.term b.term

def extendBoxMatching (w : Env) (m n : Net) (pairs : BoxPairs) (todo : List (Pin × Pin)) :
    MetaM (Option BoxPairs) := do
  let mut pairs := pairs
  let mut todo := todo

  for _ in [:todo.length + m.edges.size*2 + 1] do
    checkSystem "monoidal_diagram"
    let (a,b) :: rest := todo | return some pairs
    todo := rest
    if a.port != b.port || (a.id == 0) != (b.id == 0) then return none
    if pairs.contains (a.id,b.id) then continue
    if pairs.any (fun (i,j) => i == a.id || j == b.id) then return none
    if a.id != 0 then
      unless ← boxEq w (m.box a.id) (n.box b.id) do return none
    pairs := pairs.push (a.id,b.id)
    for p in pins (m.outputs a.id) a.id do
      todo := (m.dest p, n.dest ⟨b.id,p.port⟩) :: todo
    for p in pins (m.inputs a.id) a.id do
      todo := (m.source p, n.source ⟨b.id,p.port⟩) :: todo
  return none

def matchFinalNets? (w : Env) (l r : History) : MetaM (Option History) := do
  let m := l.last
  let n := r.last
  if m.boxes.size != n.boxes.size then return none
  if m.dom.arity != n.dom.arity || m.cod.arity != n.cod.arity then return none
  let some base ← extendBoxMatching w m n #[] [(⟨0,0⟩,⟨0,0⟩)] | return none
  let mut pairs := base
  for i in m.ids do
    if pairs.any (·.1 == i) then continue
    let mut found := false
    for j in n.ids do
      if let some new ← extendBoxMatching w m n pairs [(⟨i,0⟩,⟨j,0⟩)] then
        pairs := new
        found := true
        break
    if !found then return none
  let ps := pairs
  let offset := l.maxId
  return some (r.rename fun j =>
    if let some (i,_) := ps.find? (·.2 == j) then i else offset + j)

def includeThrough (n : Net) (p : Patch) (es : Array Edge) :
    List Edge → MetaM (Option Patch)
  | [] => return if p.convex n then some p else none
  | e :: rest => do
    checkSystem "monoidal_diagram"
    for f in es do
      if ← isDefEqDefault (p.diagram.net.color e.src) (n.color f.src) then
        let p' := {
          p with inputs := p.inputs.set! e.src.port f.src, outputs := p.outputs.set! e.dst.port f.dst }
        if let some patch ← includeThrough n p' (es.filter (· != f)) rest then
          return some patch
    return none

def embeds? (w : Env) (n : Net) (d : Diagram) (ids : Array Nat) : MetaM (Option Patch) := do
  if d.net.boxes.size != ids.size then return none
  for i in ids, b in d.net.boxes do
    unless ← boxEq w b (n.box i) do return none
  let mut p := { Patch.initial d with ids }
  let mut through := []
  for e in d.net.edges do
    if e.src.id == 0 then
      if e.dst.id == 0 then
        through := e :: through
      else
        let outside := n.source (p.sendDst e.dst)
        if ids.contains outside.id then return none
        p := { p with inputs := p.inputs.set! e.src.port outside }
    else if e.dst.id == 0 then
      let outside := n.dest (p.sendSrc e.src)
      if ids.contains outside.id then return none
      p := { p with outputs := p.outputs.set! e.dst.port outside }
    else if n.dest (p.sendSrc e.src) != p.sendDst e.dst then
      return none
  includeThrough n p
    (n.edges.filter fun e => !ids.contains e.src.id && !ids.contains e.dst.id) through.reverse

structure RewriteLemma where
  ref : Syntax
  levelParams : Array Name
  term : Expr
  symm : Bool

structure Rule where
  ref : Syntax
  dom : Expr
  cod : Expr
  lhs : Expr
  rhs : Expr
  proof : Expr
  atoms : List Expr
  classArgs : Array Expr

def mkRule (w : Env) (lem : RewriteLemma) : MetaM Rule := withRef lem.ref do
  let us ← lem.levelParams.mapM (fun _ => mkFreshLevelMVar)
  let term := lem.term.instantiateLevelParamsArray lem.levelParams us
  let (xs, _, type) ← forallMetaTelescopeReducing (← inferType term)
  let t ← readHomEquality type
  unless ← isDefEqDefault t.C w.C <&&> isDefEqDefault t.quiver w.quiver do
    throwError "monoidal_diagram: cannot match category on lemma"
  let (lhs,rhs) := if lem.symm then (t.rhs,t.lhs) else (t.lhs,t.rhs)
  let proof := term.beta xs
  let proof ← if lem.symm then mkEqSymm proof else pure proof
  let raw ← readTerm lhs t.dom t.cod
  let classArgs ← xs.filterM fun x => do
    return (← isClass? (← inferType x)).isSome
  return ⟨lem.ref,t.dom,t.cod,lhs,rhs,proof,raw.atoms.toList,classArgs⟩

def isClosed (e : Expr) : MetaM Bool :=
  if e.hasExprMVar then pure false else return !(← hasAssignableMVar e)

def rewriteAtBoxes (w : Env) (h : History) (r : Rule) (ids : Array Nat) :
    MetaM (Option History) := do
  for c in r.classArgs do
    let a ← instantiateMVars c
    if a.isMVar then
      if let .some i ← trySynthInstance (← inferType a) then
        unless ← isDefEqDefault a i do return none
  let x ← instantiateMVars r.dom
  let y ← instantiateMVars r.cod
  let lhs ← instantiateMVars r.lhs
  let rhs ← instantiateMVars r.rhs
  let pf ← instantiateMVars r.proof
  for e in [pf,lhs,rhs,x,y] do
    unless ← isClosed e do return none
  let old ← draw w.cfg lhs x y
  let some patch ← embeds? w h.last old ids | return none
  let new ← draw w.cfg rhs x y
  verifyShape old.net.dom new.net.dom
  verifyShape old.net.cod new.net.cod
  return some (h.step patch new pf)

private def withoutModifyingState {α} (x : MetaM α) : MetaM α := do
  let s ← get
  try x finally set s

def searchRule (w : Env) (h : History) (r : Rule) : MetaM (Option History) :=
  if r.atoms.length > h.last.boxes.size then pure none
  else withRef r.ref <| withoutModifyingState (go r.atoms #[])
where

  go : List Expr → Array Nat → MetaM (Option History)
    | [], ids => rewriteAtBoxes w h r ids
    | a :: rest, ids => do
      checkSystem "monoidal_diagram"
      for b in h.last.boxes do
        if ids.contains b.id then continue
        let found ← withoutModifyingState do
          unless ← w.atomEq a b.term do return none
          go rest (ids.push b.id)
        if found.isSome then return found
      return none

def rewriteOnce (w : Env) (h : History) (rules : Array Rule) : MetaM (Option History) := do
  for r in rules do
    if let some h' ← searchRule w h r then return some h'
  return none

def applyRulesInOrder (w : Env) (h : History) (rules : Array Rule) : MetaM History := do
  let mut h := h
  for r in rules do
    let some k ← searchRule w h r | throwErrorAt r.ref
      "monoidal_diagram: no match. Current diagram:\n{h.last}\nTry supplying more lemma arguments."
    h := k
  return h

def finish? (w : Env) (l r : History) : MetaM (Option Expr) := do
  let some r ← matchFinalNets? w l r | return none
  return some (← emit w l r)

/-- Alternate normalizing the two sides by first match. -/
def normalize (w : Env) (l r : History) (rules : Array Rule) :
    MetaM (Expr ⊕ History × History) := do
  let mut l := l
  let mut r := r
  let mut triedL := false
  let mut triedR := false
  let mut preferL := true
  for _ in [:w.cfg.steps+3] do
    checkSystem "monoidal_diagram"
    if let some pf ← finish? w l r then return .inl pf
    if triedL && triedR then return .inr (l,r)
    if triedR || (!triedL && preferL) then
      if let some k ← rewriteOnce w l rules then l := k else triedL := true
      preferL := false
    else
      if let some k ← rewriteOnce w r rules then r := k else triedR := true
      preferL := true
    if l.edits.size + r.edits.size > w.cfg.steps then break
  throwError "monoidal_diagram: rewrite limit. Last diagrams:\n{l.last}\n{r.last}"

inductive Mode where | left | right | both

def prove (target : Expr) (cfg : Config) (phases : Array (Mode × Array RewriteLemma)) :
    MetaM Expr := do
  let goal ← readHomEquality target
  if target.hasExprMVar then throwError "monoidal_diagram: expected goal free of metavariables"
  let w ← mkEnv cfg goal
  let lhs ← draw cfg goal.lhs goal.dom goal.cod
  let rhs ← draw cfg goal.rhs goal.dom goal.cod
  verifyShape lhs.net.dom rhs.net.dom
  verifyShape lhs.net.cod rhs.net.cod
  let mut l := History.single lhs
  let mut r := History.single rhs
  for (mode,lemmas) in phases do
    let rules ← lemmas.mapM (mkRule w)
    match mode with
    | .left => l ← applyRulesInOrder w l rules
    | .right => r ← applyRulesInOrder w r rules
    | .both =>
      match ← normalize w l r rules with
      | .inl pf => return pf
      | .inr (l',r') =>
        l := l'
        r := r'
  if let some pf ← finish? w l r then return pf
  throwError "monoidal_diagram: diagrams don't match. Last diagrams:\n{l.last}\n{r.last}"

open Lean.Elab

declare_config_elab parseConfig Config

syntax msLemma := ("← ")? term
syntax msPhase := ((&"L" <|> &"R") " => ")? "[" msLemma,* "]"

def elabLemma (stx : TSyntax ``msLemma) : TermElabM RewriteLemma := do
  let `(msLemma| $[←%$rev]? $term) := stx | throwUnsupportedSyntax

  withNewMCtxDepth <| Term.withoutModifyingElabMetaStateWithInfo <|
    withRef term do
      let e ← Term.elabTerm term none
      Term.synthesizeSyntheticMVars (postpone := .no) (ignoreStuckTC := true)
      let a ← abstractMVars e
      return ⟨stx,a.paramNames,a.expr,rev.isSome⟩

def elabPhase (stx : TSyntax ``msPhase) : TermElabM (Mode × Array RewriteLemma) :=
  match stx with
  | `(msPhase| L => [$xs,*]) => return (.left, ← xs.getElems.mapM elabLemma)
  | `(msPhase| R => [$xs,*]) => return (.right, ← xs.getElems.mapM elabLemma)
  | `(msPhase| [$xs,*]) => return (.both, ← xs.getElems.mapM elabLemma)
  | _ => throwUnsupportedSyntax

syntax (name := monoidalDiagramTac) &"monoidal_diagram" optConfig (ppSpace colGt msPhase)* : tactic

open Lean.Elab.Tactic

elab_rules : tactic
  | `(tactic| monoidal_diagram $cfg:optConfig $[$phases:msPhase]*) =>
    closeMainGoalUsing `monoidal_diagram fun target _ => do
      let target ← instantiateMVars target
      let config ← parseConfig cfg
      let lemmas ← runTermElab <| Term.withSynthesize <| phases.mapM elabPhase
      let pf ← withNewMCtxDepth do
        let pf ← prove target config lemmas
        let pf ← instantiateMVars pf
        unless ← isClosed pf do throwError "monoidal_diagram: metavariables remain"
        return mkExpectedPropHint pf target

      if config.check then withNewMCtxDepth <| withTransparency .all <| Meta.check pf
      return pf

end OAI.Tactic.MonoidalDiagram.Engine

namespace OAI.Tactic.MonoidalDiagram.Engine

open Lean Meta _root_.CategoryTheory Category MonoidalCategory

namespace Abstract

def components (ns : Array Net) : Tags × Array Expr := Id.run do
  let mut t : Tags := {}
  for n in ns do
    for e in n.edges do
      for k in [(false,e.src),(true,e.dst)] do
        if !t.contains k then t := t.insert k t.size
      let a := tagSrc t e.src
      let b := tagDst t e.dst
      if a != b then t := t.map (fun _ v => if v == b then a else v)
  let mut colors := #[]
  let mut idx : Std.HashMap Nat Nat := {}
  for n in ns do
    for e in n.edges do
      let a := tagSrc t e.src
      if !idx.contains a then
        idx := idx.insert a colors.size
        colors := colors.push (n.color e.src)
  return (t.map (fun _ v => idx[v]!), colors)

structure Model extends Env where
  tags : Tags
  colors : Array Expr
  atoms : Std.HashMap Nat Expr

namespace Model

def const (w : Model) (n : Name) (args : Array Expr) :=
  mkAppN (mkApp (mkConst n w.levels) w.C) args

def arrow (w : Model) (x y : Expr) :=
  w.const ``Quiver.Hom #[w.quiver,x,y]

def relabelShape (w : Model) : Shape → Array Nat → Shape
  | .nil, _ => .nil
  | .leaf _, ts => .leaf w.colors[ts[0]!]!
  | .pair x y, ts =>
      .pair (w.relabelShape x (ts.extract 0 x.arity)) (w.relabelShape y (ts.extract x.arity ts.size))

def outlet (w : Model) (i : Nat) (s : Shape) := (pins s i).map (tagSrc w.tags)
def inlet (w : Model) (i : Nat) (s : Shape) := (pins s i).map (tagDst w.tags)

def net (w : Model) (n : Net) : Net :=
  { n with
    dom := w.relabelShape n.dom (w.outlet 0 n.dom)
    cod := w.relabelShape n.cod (w.inlet 0 n.cod)
    boxes := n.boxes.map fun b =>
      ⟨b.id, w.relabelShape b.dom (w.inlet b.id b.dom),
       w.relabelShape b.cod (w.outlet b.id b.cod), w.atoms[b.id]!⟩ }

def history (w : Model) (h : History) (eqs : Array Expr) : History :=
  { h with first := w.net h.first
           edits := Array.zipWith
             (fun e p => { e with after := w.net e.after, proof := p }) h.edits eqs }

/-! Produce the type of each rewrite or target equation. -/

def op (w : Model) (n : Name) (args : Array Expr) :=
  let struct := w.const ``MonoidalCategory.toMonoidalCategoryStruct #[w.cat,w.monoidal]
  w.const n (#[w.cat,struct] ++ args)

def tensorObjExpr (w : Model) (x y : Expr) := w.op ``tensorObj #[x,y]

def color (w : Model) : Shape → Expr
  | .nil => w.unit
  | .leaf x => x
  | .pair x y => w.tensorObjExpr (w.color x) (w.color y)

structure Wire where
  src : Expr
  dst : Expr
  hom : Expr
  tags : Array Nat

def obj (w : Model) (s : Shape) (ts : Array Nat) :=
  w.color (w.relabelShape s ts)

def boxType (w : Model) (b : Box) :=
  w.arrow (w.obj b.dom (w.inlet b.id b.dom))
          (w.obj b.cod (w.outlet b.id b.cod))

def iso (w : Model) (back : Bool) (x y e : Expr) (ts : Array Nat) : Wire :=
  let f := w.const (if back then ``Iso.inv else ``Iso.hom) #[w.cat,x,y,e]
  if back then ⟨y,x,f,ts⟩ else ⟨x,y,f,ts⟩

def wire (w : Model) (ids : Array Nat) (l : Layout) (ts : Array Nat) :
    StateM Nat Wire := do
  match l with
  | .atom x y _ =>
    let id := ids[← get]!
    modify (· + 1)
    let ys := w.outlet id y
    return ⟨w.obj x ts,w.obj y ys,w.atoms[id]!,ys⟩
  | .refl x =>
    let a := w.obj x ts
    return ⟨a,a,w.mkId a,ts⟩
  | .leftUnitor back x =>
    let a := w.obj x ts
    return w.iso back (w.tensorObjExpr w.unit a) a (w.op ``leftUnitor #[a]) ts
  | .rightUnitor back x =>
    let a := w.obj x ts
    return w.iso back (w.tensorObjExpr a w.unit) a (w.op ``rightUnitor #[a]) ts
  | .associator back x y z =>
    let a := w.obj x (ts.extract 0 x.arity)
    let j := x.arity+y.arity
    let b := w.obj y (ts.extract x.arity j)
    let c := w.obj z (ts.extract j ts.size)
    return w.iso back (w.tensorObjExpr (w.tensorObjExpr a b) c) (w.tensorObjExpr a (w.tensorObjExpr b c))
      (w.op ``associator #[a,b,c]) ts
  | .braiding back x y =>
    let i := (if back then y else x).arity
    let u := ts.extract 0 i
    let v := ts.extract i ts.size
    let a := w.obj x (if back then v else u)
    let b := w.obj y (if back then u else v)
    let br := w.const ``SymmetricCategory.toBraidedCategory #[w.cat,w.monoidal,w.symmetric]
    return w.iso back (w.tensorObjExpr a b) (w.tensorObjExpr b a)
      (w.const ``BraidedCategory.braiding #[w.cat,w.monoidal,br,a,b]) (v ++ u)
  | .comp f g =>
    let p ← w.wire ids f ts
    let q ← w.wire ids g p.tags
    return ⟨p.src,q.dst,
      w.const ``CategoryStruct.comp #[w.catStruct,p.src,p.dst,q.dst,p.hom,q.hom],q.tags⟩
  | .tensor f g =>
    let i := (src f).arity
    let p ← w.wire ids f (ts.extract 0 i)
    let q ← w.wire ids g (ts.extract i ts.size)
    return ⟨w.tensorObjExpr p.src q.src,w.tensorObjExpr p.dst q.dst,
      w.op ``tensorHom #[p.src,p.dst,q.src,q.dst,p.hom,q.hom],p.tags ++ q.tags⟩
  | .whiskerRight f x =>
    let i := (src f).arity
    let p ← w.wire ids f (ts.extract 0 i)
    let u := ts.extract i ts.size
    let a := w.obj x u
    return ⟨w.tensorObjExpr p.src a,w.tensorObjExpr p.dst a,
      w.op ``whiskerRight #[p.src,p.dst,p.hom,a],p.tags ++ u⟩
  | .whiskerLeft x f =>
    let u := ts.extract 0 x.arity
    let a := w.obj x u
    let p ← w.wire ids f (ts.extract x.arity ts.size)
    return ⟨w.tensorObjExpr a p.src,w.tensorObjExpr a p.dst,
      w.op ``whiskerLeft #[a,p.src,p.dst,p.hom],u ++ p.tags⟩

def patch (w : Model) (p : Patch) :=
  (w.wire p.ids p.diagram.layout (p.inputs.map (tagSrc w.tags))).run' 0

def eqType (w : Model) (p q : Patch) :=
  let a := w.patch p
  mkApp3 (mkConst ``Eq [w.v.succ]) (w.arrow a.src a.dst) a.hom (w.patch q).hom

end Model

theorem ascribeProof (p : Prop) (h : p) : p := h

def emitAbstract (w : Env) (l r : History) : MetaM Expr := do
  let ns := l.nets ++ r.nets
  let (t,colors) := components ns
  let allBoxes := l.boxes ++ r.boxes
  let boxes := allBoxes.foldl (init := (#[] : Array Box)) fun bs b =>
    if bs.any (fun a => a.id == b.id) then bs else bs.push b
  let edits := l.edits ++ r.edits
  let args := #[w.C,w.cat,w.monoidal,w.symmetric] ++ colors ++ boxes.map (·.term) ++ edits.map (·.proof)
  if args.size > 512 then throwError "monoidal_diagram_light: too many arguments"
  let abs ←
    withLocalDeclD `C (.sort w.u.succ) fun C =>
    withLocalDeclD `cat (mkApp (mkConst ``Category w.levels) C) fun cat =>
    withLocalDeclD `mon (mkApp2 (mkConst ``MonoidalCategory w.levels) C cat) fun mon =>
    withLocalDeclD `sym (mkApp3 (mkConst ``SymmetricCategory w.levels) C cat mon) fun sym =>
    withLocalDeclsD (colors.map fun _ => (`X,fun _ => pure C)) fun xs => do
      let cs := mkApp2 (mkConst ``Category.toCategoryStruct w.levels) C cat
      let quiv := mkApp2 (mkConst ``CategoryStruct.toQuiver w.levels) C cs
      let m : Model := {w with C, cat, monoidal := mon, symmetric := sym, quiver := quiv, tags := t, colors := xs, atoms := {}}
      withLocalDeclsD (boxes.map fun b => (`f,fun _ => pure (m.boxType b))) fun fs => do
        let m := { m with atoms := .ofList <| ((boxes.map Box.id).zip fs).toList }
        withLocalDeclsD (edits.map fun e =>
          (`h, fun _ => pure (m.eqType e.old e.new))) fun hs => do
          let proof ← emit m.toEnv
            (m.history l (hs.extract 0 l.edits.size))
            (m.history r (hs.extract l.edits.size hs.size))
          let vs := #[C,cat,mon,sym] ++ xs ++ fs ++ hs
          let prop ← mkForallFVars vs (m.eqType l.start r.start)
          return mkApp2 (mkConst ``ascribeProof) prop (← mkLambdaFVars vs proof)
  return mkAppN abs args

def finishAbstract? (w : Env) (l r : History) : MetaM (Option Expr) := do
  let some r ← matchFinalNets? w l r | return none
  return some (← emitAbstract w l r)

/-- Alternate normalizing the two sides by first match. -/
def normalizeAbstract (w : Env) (l r : History) (rules : Array Rule) :
    MetaM (Expr ⊕ History × History) := do
  let mut l := l
  let mut r := r
  let mut triedL := false
  let mut triedR := false
  let mut preferL := true
  for _ in [:w.cfg.steps+3] do
    checkSystem "monoidal_diagram_light"
    if let some pf ← finishAbstract? w l r then return .inl pf
    if triedL && triedR then return .inr (l,r)
    if triedR || (!triedL && preferL) then
      if let some k ← rewriteOnce w l rules then l := k else triedL := true
      preferL := false
    else
      if let some k ← rewriteOnce w r rules then r := k else triedR := true
      preferL := true
    if l.edits.size + r.edits.size > w.cfg.steps then break
  throwError "monoidal_diagram_light: rewrite limit. Last diagrams:\n{l.last}\n{r.last}"

def proveAbstract (target : Expr) (cfg : Config) (phases : Array (Mode × Array RewriteLemma)) :
    MetaM Expr := do
  let goal ← readHomEquality target
  if target.hasExprMVar then throwError "monoidal_diagram_light: expected goal free of metavariables"
  let w ← mkEnv cfg goal
  let lhs ← draw cfg goal.lhs goal.dom goal.cod
  let rhs ← draw cfg goal.rhs goal.dom goal.cod
  verifyShape lhs.net.dom rhs.net.dom
  verifyShape lhs.net.cod rhs.net.cod
  let mut l := History.single lhs
  let mut r := History.single rhs
  for (mode,lemmas) in phases do
    let rules ← lemmas.mapM (mkRule w)
    match mode with
    | .left => l ← applyRulesInOrder w l rules
    | .right => r ← applyRulesInOrder w r rules
    | .both =>
      match ← normalizeAbstract w l r rules with
      | .inl pf => return pf
      | .inr (l',r') =>
        l := l'
        r := r'
  if let some pf ← finishAbstract? w l r then return pf
  throwError "monoidal_diagram_light: diagrams don't match. Last diagrams:\n{l.last}\n{r.last}"

syntax (name := monoidalDiagramLightTac) &"monoidal_diagram_light" optConfig (ppSpace colGt msPhase)* : tactic

open Lean.Elab
open Lean.Elab.Tactic

elab_rules : tactic
  | `(tactic| monoidal_diagram_light $cfg:optConfig $[$phases:msPhase]*) =>
    closeMainGoalUsing `monoidal_diagram_light fun target _ => do
      let target ← instantiateMVars target
      let config ← parseConfig cfg
      let lemmas ← runTermElab <| Term.withSynthesize <| phases.mapM elabPhase
      let pf ← withNewMCtxDepth do
        let pf ← proveAbstract target config lemmas
        let pf ← instantiateMVars pf
        unless ← isClosed pf do throwError "monoidal_diagram_light: metavariables remain"
        return mkExpectedPropHint pf target

      if config.check then withNewMCtxDepth <| withTransparency .all <| Meta.check pf
      return pf

end Abstract

end OAI.Tactic.MonoidalDiagram.Engine
