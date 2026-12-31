module

public import OAI.Tactic.FiniteModel.Emitter.Dag
public import OAI.Tactic.FiniteModel.Ground.GroundingScalar
public import OAI.Tactic.SIMD.Packed

/-! Executing low scalar terms. -/

namespace OAI.Tactic.FiniteModel.Emitter
open SIMD Ground

public theorem readPacked (α : Type) [Codec α] (n x : Nat) :
    Low.lookup (α := α) (Table.packed n x) = Col.get n (lane n _ x) :=
  funext fun _ => Codec.encode_decode _

public meta section
open Lean Meta
open Reify (readNat)

structure Root where
  lot : C
  arg : C
deriving Inhabited

def Root.sem (r : Root) :=
  ap ``Base.mk #[r.lot.sem,r.arg.W,r.arg.sem]

structure FrameCols where
  root : Root
  idx : C
deriving Inhabited

namespace FrameCols

def sem (e : FrameCols) :=
  ap ``Frame.mk #[e.root.sem,e.idx.W,e.idx.sem]

def n (e : FrameCols) := e.idx.n

private def applyLemma (e : FrameCols) (name : Name) (args : Array Expr) :=
  ap name (#[e.idx.N,e.sem] ++ args)

private def table (w : Nat) (f : Expr) : M (C × Expr) := do
  if let some r := (← get).tables[f]? then return r
  let_expr Low.lookup _ _ t := f | throwError "expected LUT"
  let some t ← whnfUntil t ``Table.packed | throwError "expected Table.packed"
  let_expr Table.packed α codec m x := t | throwError "expected packed LUT"
  let n ← readNat m
  let d ← readNat x
  let x ← if x.isConst then pure x else auxDef (mkConst ``Nat) x
  let c ← packed n w d x
  let pf := ap ``readPacked #[α,codec,c.N,x]
  modify fun s => { s with tables := s.tables.insert f (c,pf) }
  return (c,pf)

private def var (e : FrameCols) (w : Nat) (v : Expr) : M (C × Expr) := do
  match_expr v with
  | Low.Var.lot => return (e.root.lot,e.applyLemma ``Runs.lot #[])
  | Low.Var.idx _ => return (← e.idx.extract 0 w,e.applyLemma ``Runs.idx #[N w])
  | Low.Var.piece _ s =>
    return (← e.root.arg.extract (← readNat s) w,e.applyLemma ``Runs.piece #[N w,s])
  | _ => throwError "expected low variable"

private def scalar? : Reify.Node → Option Backend.Scalar
  | .var .. | .lookup .. => none
  | .lit k => some (.lit k)
  | .extract s .. => some (.extract s)
  | .app .. => some .app
  | .not .. => some .not
  | .mux .. => some .mux
  | .and .. => some .and
  | .or .. => some .or
  | .xor .. => some .xor
  | .eq .. => some .eq
  | .ult .. => some .ult
  | .shl .. => some .shl
  | .lshr .. => some .lshr
  | .add .. => some .add
  | .sub .. => some .sub
  | .mul .. => some .mul
  | .udiv .. => some .udiv
  | .umod .. => some .umod

private partial def execute (e : FrameCols) (t : Reify.Bits) : M (C × Expr) := do
  let key := (e.n,e.sem,t.tm)
  if let some r := (← get).runs[key]? then return r
  let r ← step
  modify fun s => { s with runs := s.runs.insert key r }
  return r
where
  step : M (C × Expr) := do
    let node ← t.node
    match node with
    | .var v => e.var t.w v
    | .lookup f i =>
      let (a,proof) ← table t.w f
      let (c,h) ← execute e i
      let pf := e.applyLemma ``Runs.lookup #[a.W,c.W,f,i.tm,c.sem,h,a.N,a.sem,proof]
      return (← a.lookup c,pf)
    | _ =>
      let some op := scalar? node | throwError "expected scalar"
      let args := node.children
      let (cs,proofs) := (← args.mapM (execute e)).unzip
      let c ← make e.n t.w (.scalar op) cs
      let (ctor,params) := node.head t.w
      let pf := e.applyLemma ((``Runs).str ctor.getString!)
        (params ++ args.map (·.tm) ++ cs.map (·.sem) ++ proofs)
      return (c,pf)

/-- Evaluate word and certify `Runs`. -/
def eval (e : FrameCols) (w : Nat) (t : Expr) : M (C × Expr) := do
  let r ← (← read).simplify ⟨w,t⟩
  let (c,pf) ← execute e r.toBits
  return (c,e.applyLemma ``Runs.original #[N w,t,r.tm,c.sem,pf,r.proof])

end FrameCols

def Root.top (r : Root) : M FrameCols :=
  return ⟨r, ← lit r.lot.n 0 0⟩

end
end OAI.Tactic.FiniteModel.Emitter
