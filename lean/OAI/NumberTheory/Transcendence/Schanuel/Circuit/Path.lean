module

public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Syntax

/-!
Circuit tactic implementation: comparing paths of gates.
-/

@[expose] public section
namespace OAI.NumberTheory.Transcendence.Schanuel.Circuit

public meta section
namespace Script
open Checks Lean Meta

/-- A certified change from `start` to `stop`. -/
structure Edit where
  start : G
  stop : G
  diff? : Option Expr
  deriving Inhabited

namespace Edit
def same (g : G) : Edit := ⟨g,g,none⟩
def diff (e : Edit) : Expr := e.diff?.getD (refl .zero e.start.ty e.start)

def ofThm (start stop : G) (regs : Array Expr) (nm : Name)
    (args : Array Expr) : Edit :=
  let c := start.cx
  match c.co? with
  | some co => ⟨start,stop,some (mkAppN (mkApp (c.f nm regs) co) args)⟩
  | none => -- These algorithms are called in a context with coherence.
    -- (Fallback unused, would not establish the requested transition.)
    same start

def rev (e : Edit) : Edit :=
  ⟨e.stop,e.start,e.diff?.map (sym .zero e.start.ty e.start e.stop)⟩

def thenE (e d : Edit) : Edit :=
  ⟨e.start,d.stop, match e.diff?, d.diff? with
    | none, o | o, none => o
    | some p, some q => some (tr .zero e.start.ty e.start e.stop d.stop p q)⟩

def seq (e d : Edit) : Edit :=
  let x := e.start
  let y := d.start
  ⟨x.seq y,e.stop.seq d.stop, if e.diff?.isSome || d.diff?.isSome then
    some (x.cx.f ``seqcongr #[x.a,x.b,y.b,x,e.stop,y,d.stop,e.diff,d.diff]) else none⟩

def par (e d : Edit) : Edit :=
  let x := e.start
  let y := d.start
  ⟨x.par y,e.stop.par d.stop, if e.diff?.isSome || d.diff?.isSome then
    some (x.cx.f ``parcongr #[x.a,x.b,y.a,y.b,x,e.stop,y,d.stop,e.diff,d.diff]) else none⟩

def inv (e : Edit) : Edit :=
  let x := e.start
  ⟨x.inv,e.stop.inv,e.diff?.map (fun p =>
    x.cx.f ``invcongr #[x.a,x.b,x,e.stop,p])⟩
end Edit

/-- Push inverses to atoms (not needed in structural expressions). -/
def GTree.pushInv (rev : Bool) (t : GTree) : GTree × Edit :=
  if t.allPerm then
    let x := if rev then t.i else t
    (x, .same x.g)
  else match t with
  | inv g x =>
    let (p,e) := x.pushInv (!rev)
    let d := Edit.ofThm g.inv.inv g #[g.a,g.b] ``invG_invG #[g]
    (p, if rev then d.thenE e else e)
  | seq g h x y =>
    let (p,e) := x.pushInv rev
    let (q,d) := y.pushInv rev
    if rev then
      let r := Edit.ofThm (g.seq h).inv (h.inv.seq g.inv)
        #[g.a,g.b,h.b] ``invG_seq #[g,h]
      (q.s p,r.thenE (d.seq e))
    else (p.s q,e.seq d)
  | par g h x y =>
    let (p,e) := x.pushInv rev
    let (q,d) := y.pushInv rev
    let r := Edit.ofThm (g.par h).inv (g.inv.par h.inv)
      #[g.a,g.b,h.a,h.b] ``invG_par #[g,h]
    (p.p q, if rev then r.thenE (e.par d) else e.par d)
  | _ => let x := if rev then t.i else t; (x,.same x.g)

structure Step where
  atom : G
  inverse : Bool
  tailR : R
  deriving Inhabited

def Step.g (s : Step) : G := if s.inverse then s.atom.inv else s.atom
def Step.lift (s : Step) : G := s.g.par (.idG s.tailR)

/-- Normal form: alternate structural gates with atoms on the first register. -/
inductive Line where
  | pure (p : GTree)
  | snoc (prev : G) (l : Line) (s : Step) (p : GTree)
  deriving Inhabited

namespace Line

def g : Line → G
  | .pure t => t.g
  | .snoc a _ s p => (a.seq s.lift).seq p.g

def endStep (l : Line) (s : Step) (p : GTree) : Line := .snoc l.g l s p

/-- path ; t -/
def post (l : Line) (t : GTree) : Line × Edit :=
  match l with
  | .pure p => (.pure (p.s t), .same (p.g.seq t.g))
  | .snoc a k s p =>
    let z := k.endStep s (p.s t)
    let b := a.seq s.lift
    (z, Edit.ofThm (l.g.seq t.g) z.g #[b.a,b.b,p.g.b,t.g.b] ``seq_assoc #[b,p.g,t.g])

end Line

/-- Sew gate g (under spectator) onto path. -/
def GTree.sew (l : Line) (t : R) (gt : GTree) : Line × Edit :=
  let whole := l.g.seq (gt.g.par (.idG t))
  if gt.allPerm then l.post (gt.p (.idG t)) else
  match gt with
  | seq g h x y =>
    let (k,e) := x.sew l t
    let (z,d) := y.sew k t
    (z, .ofThm whole z.g #[g.a,g.b,h.b,l.g.a,t] ``sewseq
      #[l.g,g,h,k.g,z.g,e.diff,d.diff])
  | par g h x y =>
    let (l0,e0) := l.post (.assoc g.a h.a t)
    let (l1,e1) := x.sew l0 (h.a.p t)
    let (l2,e2) := l1.post (.hop g.b h.a t)
    let (l3,e3) := y.sew l2 (g.b.p t)
    let (z,e4) := l3.post (.s (.i (.assoc h.b g.b t)) (.p (.swap h.b g.b) (.idG t)))
    (z, .ofThm whole z.g #[g.a,g.b,h.a,h.b,l.g.a,t] ``sewpar
      #[l.g,g,h,l0.g,l1.g,l2.g,l3.g,z.g,e0.diff,e1.diff,e2.diff,e3.diff,e4.diff])
  | _ =>
    -- atom or inverse thereof
    let s : Step := match gt with
      | inv a _ => ⟨a,true,t⟩
      | _ => ⟨gt.g,false,t⟩
    let z := l.endStep s (.idG whole.b)
    (z, (Edit.ofThm z.g whole #[whole.a,whole.b] ``seq_id #[whole]).rev)

def pathOf (t : GTree) : Line × Edit :=
  if t.allPerm then (.pure t, .same t.g)
  else
    let (g,e) := t.pushInv false
    let (k,d) := g.sew (.pure (.i (.right g.g.a))) g.g.cx.o
    let (z,b) := k.post (.right g.g.b)
    (z, e.thenE (.ofThm g.g z.g #[g.g.a,g.g.b] ``sewn
      #[g.g,k.g,z.g,d.diff,b.diff]))

abbrev Pin := R × Nat
abbrev Bundle := Tree Pin

def marks (a : R) (k : Nat := 0) : Bundle := a.tree.stamp k
def ids (s : Bundle) := (s.map Prod.snd).flat

def GTree.move (t : GTree) (x : Bundle) (rev := false) : MetaM Bundle :=
  if let some y := t.tour rev x then pure y
  else throwError "circuit encountered a shape mismatch in gate {t.g.e} : {t.g.ty}"

def bothParts (p : Bundle) : MetaM (Bundle × Bundle) :=
  if let .p a b := p then pure (a,b)
  else throwError "circuit expected a register pair"

def weave (c : Cx) (x y : Bundle) : MetaM GTree :=
  if let some z := x.route? c Prod.fst Prod.snd y then pure z
  else throwError "circuit can't route the wires"

def gateEq (a b : G) : MetaM Bool := do
  if a.e == b.e then return true
  withReducible <| isDefEq a.e b.e

/-- Check whether consecutive steps on the same wires cancel. -/
def Step.cancel? (s t : Step) : MetaM (Option Expr) := do
  if s.inverse == t.inverse then return none
  let g := s.atom
  if !(← gateEq g t.atom) then return none
  if s.inverse then
    return some (Edit.ofThm g.inv.inv g #[g.a,g.b] ``invG_invG #[g]).rev.diff
  return some (refl .zero t.g.ty t.g)

def Edit.snoc (e : Edit) (s : Step) (p : GTree) :=
  (e.seq (.same s.lift)).seq (.same p.g)

/-- Interchange disjoint steps on the end of a path. -/
def swapEnd (k : Line) (s : Step) (mid : GTree) (t : Step) (out : GTree) :
    MetaM (Line × Edit) := do
  let g := s.g
  let h := t.g
  let b := marks g.b
  let x := marks s.tailR b.size
  -- mid : (b,x) ↦ (c,u), c coming entirely from x
  let (hc,u) ← bothParts (← mid.move (.p b x))
  let some cut := x.split g.cx Prod.fst (fun a => (ids hc).contains a.2)
    | throwError "circuit can't split wires"
  let z := cut.r
  let G := Tree.reg g.cx Prod.fst z
  let f ← weave g.cx x (.p hc z)
  let j ← weave g.cx (.p b z) u
  let hop := GTree.hop
  let lead (r : R) := GTree.p (.idG r) f
  let trail (r : R) := GTree.p (.idG r) j
  let im ← structural mid (.s (lead g.b) (.s (hop g.b h.a G) (trail h.a)))
  let (q,e) := k.post (.s (lead g.a) (hop g.a h.a G))
  let fin := GTree.s (hop g.b h.b G) ((trail h.b).s out)
  let t' := { t with tailR := g.a.p G }
  let s' := { s with tailR := h.b.p G }
  let path := (q.endStep t' (hop h.b g.a G)).endStep s' fin
  let start := ((k.endStep s mid).endStep t out).g
  return (path, .ofThm start path.g #[g.a,g.b,h.a,h.b,s.tailR,t.tailR]
    ``swapStep #[G,k.g.a,out.g.b,k.g,g,mid.g,h,out.g,f.g,j.g,q.g,im,e.diff])

/-- Locate a causally last atom on the specified wires; if successful bring it
to the end. `pins` is the annotation of the output wires by IDs, `want` the
desired IDs in order. As we track back through a disjoint step we allocate
fresh IDs for its inputs. -/
def surface (test : Step → MetaM Bool) (want : List Nat) (pins : Bundle) :
    Line → MetaM (Option (Line × Edit))
  | .pure _ => pure none
  | .snoc _ k s p => do
    let (b,r) ← bothParts (← p.move pins true)
    if ids b == want && (← test s) then
      let l := k.endStep s p
      return some (l,.same l.g)
    if (ids b).any want.contains then return none
    let fresh := (ids pins).foldl max 0 + 1
    let result ← surface test want (.p (marks s.g.a fresh) r) k
    let some (l,e) := result | return none
    let .snoc _ j t mid := l | throwError "expected surfaced atom"
    let (k',d) ← swapEnd j t mid s p
    return some (k',(e.snoc s p).thenE d)

/-- Cancel adjacent inverse steps (adjacency modulo disjoint interchanges). -/
def reducePath : Line → MetaM (Line × Edit)
  | .pure p => pure (.pure p,.same p.g)
  | .snoc _ k t p => do
    let (k₁,e) ← reducePath k
    let b := marks t.g.a
    let y := marks t.tailR b.size
    let some (k₂,d) ← surface (fun s => do return (← s.cancel? t).isSome)
          (ids b) (.p b y) k₁
      | return (k₁.endStep t p, e.snoc t p)
    let .snoc _ k' s mid := k₂ | throwError "expected cancelland"
    let some ih ← s.cancel? t | throwError "expected inverse step"
    let g := s.g
    let (_,x) ← bothParts (← mid.move (.p b y) true)
    let f ← weave g.cx x y
    let im ← structural mid (.p (.idG g.b) f)
    let (q,r) := k'.post (.s (.p (.idG g.a) f) p)
    let z := Edit.ofThm (k₂.endStep t p).g q.g
      #[g.a,g.b,s.tailR,t.tailR,k'.g.a,p.g.b] ``cancelStep
      #[k'.g,g,mid.g,t.g,p.g,f.g,q.g,ih,im,r.diff]
    return (q, ((e.thenE d).snoc t p).thenE z)

/-- If two paths represent the same gate up to permutations on input and output,
find a certifying input permutation given the output one by successively matching
the last atom. Does not attempt completeness (e.g. nullary gates). -/
def align (r : Line) (d : GTree) : Line → MetaM (GTree × Edit)
  | .pure p => do
    let .pure q := r | throwError "unmatched gate on RHS"
    let u := (p.s d).s q.i
    let d1 := Edit.ofThm (q.g.inv.seq q.g) (.idG q.g.b)
      #[q.g.a,q.g.b] ``inv_seq_self #[q.g]
    let pd := p.g.seq d.g
    let e := Edit.ofThm (u.g.seq q.g) (pd.seq d1.start)
      #[pd.a,pd.b,q.g.a,q.g.b] ``seq_assoc #[pd,q.g.inv,q.g]
    let e := e.thenE (.seq (.same pd) d1)
    let e := e.thenE (.ofThm e.stop pd #[pd.a,pd.b] ``seq_id #[pd])
    return (u,e.rev)
  | .snoc _ p s a => do
    let g := s.g
    let pinsG := marks g.b
    let x := marks s.tailR pinsG.size
    let pins ← (a.s d).move (.p pinsG x)
    let some (r',e) ← surface (fun t => gateEq t.g g) (ids pinsG) pins r
      | throwError "no match for LHS gate {g.e} in right path"
    let .snoc _ q t b := r' | throwError "expected surfaced atom"
    let (_,y) ← bothParts (← b.move pins true)
    let v ← weave g.cx x y
    let c ← structural (a.s d) (.s (.p (.idG g.b) v) b)
    let (u,z) ← align q (.p (.idG g.a) v) p
    let l := p.endStep s a
    let ed := Edit.ofThm (l.g.seq d.g) (u.g.seq r'.g)
      #[g.a,g.b,s.tailR,t.tailR,p.g.a,q.g.a] ``Checks.compare
      #[a.g.b,b.g.b,p.g,q.g,g,a.g,b.g,u.g,v.g,d.g,c,z.diff]
    return (u, ed.thenE (.seq (.same u.g) e.rev))

/-- Normalize a gate to a reduced path. -/
def lay (g : GTree) : MetaM (Line × Edit) := do
  let (l,p) := pathOf g
  let (r,q) ← reducePath l
  return (r,p.thenE q)

/-- Solve two circuits up to permutation on input. -/
def matchInput (g h : GTree) : MetaM (GTree × Edit) := do
  let (l,p) ← lay g
  let (r,q) ← lay h
  let (u,i) ← align r (.idG g.g.b) l
  let e := Edit.ofThm l.g (u.g.seq r.g)
    #[l.g.a,r.g.a,l.g.b] ``abraid #[l.g,r.g,u.g,i.diff]
  return (u,(p.thenE e).thenE (.seq (.same u.g) q.rev))

/-- Solve a gate identity. -/
def solveGate (g h : GTree) : MetaM Expr := do
  if g.allPerm && h.allPerm then return ← structural g h
  let (u,e) ← matchInput g h
  let j ← structural u (.idG g.g.a)
  return (Edit.ofThm g.g h.g #[g.g.a,g.g.b] ``finished_gate #[g.g,h.g,u.g,e.diff,j]).diff

end Script
end

end OAI.NumberTheory.Transcendence.Schanuel.Circuit
