module

public import OAI.Tactic.FiniteModel.Emitter.Forward
public import OAI.Tactic.FiniteModel.Ground.GroundingInput
public import OAI.Tactic.FiniteModel.Ground.GroundingOutput

/-! Groups and rows. -/

public meta section
namespace OAI.Tactic.FiniteModel.Emitter
open Lean SIMD Ground
open Meta
open Reify (readNat)

private def lotsInfo (s : Session) : MetaM (Nat × Expr) := do
  let_expr Col.get _ n e := (← val s.lotsName) | throwError "expected lots"
  return (← readNat n,e)

/-- Hint: can we skip rigidity? The registry lots ≤ 256 so we expect
one chunk; check for zeros or the top bit plane all zero. This affects
the proof strategy (`neverPin`), not validity. -/
def simple (s : Session) : MetaM Bool := do
  let (n,e) ← lotsInfo s
  let v ← val e.constName!
  if n > 256 then return false
  if v.isAppOf ``Col.lit then return true
  let_expr lane _ _ d := v | return false
  let some b := bigNat? (← val d.constName!) | return false
  return (b >>> (31*n)) == 0

private def lots : M C := do
  let (n,e) ← lotsInfo (← session)
  column n e

private def load (t : Expr) : M (C × C) := do
  let_expr SAT.ofColumns m n r l := (← val t.constName!) | throwError "expected clauses"
  return (← column (← readNat m) r, ← column (← readNat n) l)

private def field (rows : C) (name : Name) : M C :=
  col rows.n (ap name #[rows.sem])

def Session.inputs (s : Session) := ap ``Inputs #[s.setup,s.lots,s.input]
def Session.outputs (s : Session) := ap ``Outputs #[s.setup,s.lots,s.output,s.goal]

private def inputMatch (lits : C) (e : FrameCols) (s l : C) (f d : Expr) : M Expr := do
  let active ← yes e.n
  let args := #[← setup,lits.table,s.N,e.sem,s.sem,l.sem]
  match_expr f with
  | Low.Face.plain w =>
    return ap ``Input.plain (args ++ #[w,d,← forward lits e active s l d])
  | Low.Face.head a =>
    let fwd := (← num) == 0
    let (head,ph) ← pick lits active s l
    let m ← atom fwd e active head a
    if fwd then
      let h ← forward lits e active s l d
      return ap ``Input.forward (args ++ #[a,d,head.sem,ph,m,h])
    else
      let (code,p) ← pick lits active s l
      let h ← back true e code d
      return ap ``Input.backward (args ++ #[a,d,head.sem,code.sem,ph,m,p,h])
  | _ => throwError "expected rule face"

def inputs : M Seg := do
  let job ← session
  groups job.inputs (← num) fun start n => do
    let name := job.rule (← num)
    let_expr Low.rule rule := (← val name) | throwError "expected rule"
    let_expr Low.Rule.mk guard lo hi f d := rule | throwError "expected rule"
    let args ← data n (← num)
    let (allRows,lits) ← load job.input
    let lots ← lots
    let rows ← allRows.drop start n
    let v ← (← field rows ``Ground.Row.lo).extract 24 8
    let e ← Root.top ⟨← lots.lookup v,args⟩
    let (test,t) ← e.eval 1 guard
    let (lower,l) ← e.eval 24 lo
    let (upper,r) ← e.eval 24 hi
    let h ← inputMatch lits e (← field rows ``Ground.Row.start)
      (← field rows ``Ground.Row.len) f d
    let good ← checking ``Input.good #[job.setup,lits.table,N n,rows.sem,lots.N,lots.sem,
      v.sem,args.W,args.sem,guard,lo,hi,f,d,test.sem,lower.sem,upper.sem,
      mkConst (subName name),t,l,r,h]
    return ap ``Input.inputs #[job.setup,lits.sem,N n,job.lots,allRows.N,lits.N,
      N start,allRows.sem,ok,good]

private def outputMatch (lits : C) (b : Root) (active s l : C) (d : Expr) : M Expr := do
  let (p,pos,c) ← halfOpen active (← lit s.n 32 0) l
  let pack ← Pack.pair (← Pack.root b) (Pack.one s)
  let ((b',hb),(s',hs)) ← pack.gather p
  let code ← lits.lookup (← s'.add pos)
  let h ← backGroups (← b'.top) code d
  return ap ``Output.viaExpansion #[← setup,lits.N,lits.sem,s.N,b.sem,active.sem,
    s.sem,l.sem,d,p.N,p.sem,pos.sem,b'.sem,s'.sem,c,hb,hs,h]

def outputs : M Seg := do
  let job ← session
  let start ← num
  let n ← num
  if n == 0 then return empty job.outputs start
  let_expr Low.Query.mk qn ltm ixTm keep d := (← val job.goal.constName!)
    | throwError "expected query"
  let u ← data n 8
  let row ← data n 32
  let arg ← (← lit n 32 start).add (← index n 32)
  let e ← Root.top ⟨← lit n 32 0,arg⟩
  let (lot,a) ← e.eval 32 ltm
  let (ix,b) ← e.eval 24 ixTm
  let (active,c) ← e.eval 1 keep
  let lots ← lots
  let (allRows,lits) ← load job.output
  let rows ← allRows.lookup row
  let h ← outputMatch lits ⟨lot,arg⟩ active (← field rows ``Ground.Row.start)
    (← field rows ``Ground.Row.len) d
  let pf ← checking ``Output.outputs #[job.setup,lots.N,lots.sem,
    allRows.N,lits.N,allRows.sem,lits.sem,qn,ltm,ixTm,keep,d,N start,N n,
    lot.sem,ix.sem,active.sem,u.sem,row.sem,ok,ok,a,b,c,h]
  return ⟨start,n,pf⟩

end OAI.Tactic.FiniteModel.Emitter
