module

public import OAI.Tactic.FiniteModel.Emitter.Back
public import OAI.Tactic.FiniteModel.Ground.GroundingForward

/-! Expansion, lifting and forward paths. -/

public meta section
namespace OAI.Tactic.FiniteModel.Emitter
open Lean Ground

/-- Lift several columns (packed as one) to child rows along a parent
index column; `finish` processes the lifted column and proof. -/
structure Pack (α : Type) where
  source : C
  finish : C → C → Expr → M α

namespace Pack

def one (x : C) : Pack (C × Expr) := ⟨x, fun _ y h => pure (y,h)⟩

def pair {α β : Type} (a : Pack α) (b : Pack β) : M (Pack (α × β)) := do
  let x := a.source
  let z := b.source
  return ⟨← x.app z, fun p y h => do
    let args := #[x.N,p.sem,x.W,z.W,x.sem,z.sem,y.sem,h]
    let l ← a.finish p (← y.extract z.w x.w) (ap ``Lift.left args)
    let r ← b.finish p (← y.extract 0 z.w) (ap ``Lift.right args)
    return (l,r)⟩

def root (r : Root) : M (Pack (Root × Expr)) := do
  let a ← pair (one r.lot) (one r.arg)
  return ⟨a.source, fun p y h => do
    let ((lot,hl),(arg,ha)) ← a.finish p y h
    return (⟨lot,arg⟩,ap ``liftBase
      #[r.lot.N,p.sem,r.arg.W,r.lot.sem,lot.sem,r.arg.sem,arg.sem,hl,ha])⟩

def gather {α : Type} (a : Pack α) (p : C) : M α := do
  let x := a.source
  let h := ap ``Lift.gather #[x.N,p.sem,x.W,x.sem]
  a.finish p (← x.lookup p) h

end Pack

/-- Read COVER for closed ranges. -/
private def covers (active lo hi : C) : M (C × C × Expr) := do
  let m ← num
  let first ← data lo.n 32
  let p ← data m 32
  let pos ← data m lo.w
  let last ← data m lo.w
  let next ← data m 32
  let h ← checking ``Expansion.covers #[lo.N,lo.W,active.sem,lo.sem,hi.sem,p.N,p.sem,
    pos.sem,first.sem,last.sem,next.sem,ok,ok]
  return (p,pos,h)

/-- Read COVER for half-open ranges. -/
def halfOpen (active lo hi : C) : M (C × C × Expr) := do
  let a ← active.and (← lo.ult hi)
  covers a lo (← hi.sub (← lit lo.n lo.w 1))

private def expands (e : FrameCols) (active : C) (w : Nat) (r : Expr) : M (C × C × Expr) := do
  let args := #[active.N,e.sem,active.sem,N w]
  if r.isAppOf ``Low.Range.full then
    if w > 2^20 then throwError "loop too wide"
    let (p,j,h) ← covers active (← lit e.n w 0) (← lit e.n w (2^w-1))
    return (p,j,ap ``expandsFull (args ++ #[p.N,p.sem,j.sem,h]))
  let_expr Low.Range.pair _ a b := r | throwError "expected range"
  let (lo,l) ← e.eval w a
  let (hi,u) ← e.eval w b
  let (p,j,h) ← halfOpen active lo hi
  return (p,j,ap ``expandsPair (args ++ #[p.N,p.sem,j.sem,a,b,lo.sem,hi.sem,l,u,h]))

/-- Read OFFSET. -/
def pick (lits active s l : C) : M (C × Expr) := do
  let off ← (← data s.n (← num)).extract 0 32
  let proof ← checking ``picks #[s.N,lits.N,lits.sem,active.sem,s.sem,l.sem,off.sem]
  let code ← lits.lookup (← active.mux (← s.add off) (← lit s.n 32 0))
  return (code,proof)

/-- Read FWD. -/
partial def forward (lits : C) (e : FrameCols) (active s l : C) (d : Expr) : M Expr := do
  let args := #[← setup,lits.table,s.N,e.sem,active.sem,s.sem,l.sem]
  if (← num) == 0 then return ← checking ``Forward.off (args.push d)
  match_expr d with
  | Low.D.lit a =>
    let (code,p) ← pick lits active s l
    let h ← atom false e active code a
    return ap ``Forward.lit (args ++ #[a,code.sem,p,h])
  | Low.D.or a b =>
    let ha ← forward lits e active s l a
    let hb ← forward lits e active s l b
    return ap ``Forward.or (args ++ #[a,b,ha,hb])
  | Low.D.guard t a =>
    let (v,r) ← e.eval 1 t
    let h ← forward lits e (← active.and v) s l a
    return ap ``Forward.guard (args ++ #[t,a,v.sem,r,h])
  | Low.D.loop w r a =>
    let (p,j,c) ← expands e active (← SIMD.Reify.readNat w) r
    let pack ← Pack.pair (← Pack.root e.root) (← Pack.pair (Pack.one s) (Pack.one l))
    let ((b,hb),(s',hs),(l',hl)) ← pack.gather p
    let h ← forward lits ⟨b,j⟩ (← yes p.n) s' l' a
    return ap ``Forward.loop (args ++
      #[w,r,a,p.N,p.sem,j.sem,b.sem,s'.sem,l'.sem,c,hb,hs,hl,h])
  | _ => throwError "expected body"

end OAI.Tactic.FiniteModel.Emitter
