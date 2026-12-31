module

public import OAI.Tactic.FiniteModel.Emitter.Scalar
public import OAI.Tactic.FiniteModel.Ground.GroundingBack

/-! Matching literals and backward paths; runs. -/

public meta section
namespace OAI.Tactic.FiniteModel.Emitter
open Lean SIMD Ground
open Reify (readNat)

private def pin (id : Nat) (lot arg : C) : M (C × Expr) := do
  let args := #[← setup,arg.N,N id,arg.W,lot.sem,arg.sem]
  if (← read).simple then
    return (← lit lot.n 1 0,ap ``neverPin args)
  let name := (← session).symbol id
  let_expr Low.rigidity _ t := (← val name) | throwError "expected rigid"
  let (r,h) ← (← Root.top ⟨lot,arg⟩).eval 1 t
  return (r,ap ``viaPin (args ++ #[r.sem,t,mkConst (subName name),h]))

def atom (inv : Bool) (e : FrameCols) (active code : C) (a : Expr) : M Expr := do
  let_expr Low.Lit.mk id neg w t := a | throwError "expected literal"
  let (arg,r) ← e.eval (← readNat w) t
  let (rigid,p) ← pin (← readNat id) e.root.lot arg
  let page := (← session).page (← readNat id)
  let_expr Reads _ _ _ k tag m data := (← getConstInfo page).type | throwError "expected page"
  let c ← column (← readNat m) data
  checking ``Ground.atom #[← setup,arg.N,toExpr inv,e.sem,active.sem,code.sem,id,neg,w,t,
    arg.sem,rigid.sem,k,tag,m,c.sem,r,p,mkConst page]

private def allowed (e : FrameCols) (r : Expr) (j : C) : M Expr := do
  let args := #[j.N,e.sem,j.W]
  if r.isAppOf ``Low.Range.full then
    return ap ``allowedFull (args.push j.sem)
  let_expr Low.Range.pair _ a b := r | throwError "expected range"
  let (l,hl) ← e.eval j.w a
  let (u,hu) ← e.eval j.w b
  checking ``allowedPair (args ++ #[a,b,j.sem,l.sem,u.sem,hl,hu])

/-- Read BACK. -/
partial def back (inv : Bool) (e : FrameCols) (code : C) (d : Expr) : M Expr := do
  let args := #[← setup,code.N,toExpr inv,e.sem,code.sem]
  match_expr d with
  | Low.D.lit a =>
    return ap ``Back.lit (args ++ #[a,← atom inv e (← yes e.n) code a])
  | Low.D.or a b =>
    if (← num) == 0 then
      return ap ``Back.left (args ++ #[a,b,← back inv e code a])
    else
      return ap ``Back.right (args ++ #[a,b,← back inv e code b])
  | Low.D.guard t a =>
    let (v,h) ← e.eval 1 t
    checking ``Back.guard (args ++ #[t,a,v.sem,h,← back inv e code a])
  | Low.D.loop w r a =>
    let j ← data e.n (← readNat w)
    let h ← allowed e r j
    let tail ← back inv ⟨e.root,j⟩ code a
    return ap ``Back.loop (args ++ #[w,r,a,j.sem,h,tail])
  | _ => throwError "expected body"

structure Seg where
  start : Nat
  n : Nat
  proof : Expr
deriving Inhabited

def Seg.type (x : Seg) (p : Expr) :=
  ap ``Run #[N x.start,N x.n,p]

def empty (p : Expr) (start : Nat) : Seg :=
  ⟨start,0,ap ``runEmpty #[p,N start]⟩

def combine (p : Expr) (start : Nat) (xs : Array Seg) : Seg := Id.run do
  if xs.isEmpty then return empty p start
  combineM xs fun a b =>
    pure ⟨a.start,a.n+b.n,
      ap ``runJoin #[p,N a.start,N a.n,N b.n,a.proof,b.proof]⟩

/-- Count followed by groups, each starting with its length. -/
def groups (p : Expr) (start : Nat) (go : Nat → Nat → M Expr) : M Seg := do
  let mut xs := #[]
  let mut s := start
  for _ in [:(← num)] do
    let n ← num
    xs := xs.push (⟨s,n,← go s n⟩ : Seg)
    s := s+n
  return combine p start xs

private def slice (e : FrameCols) (s n : Nat) : M FrameCols :=
  return ⟨⟨← e.root.lot.drop s n,← e.root.arg.drop s n⟩,← e.idx.drop s n⟩

def backGroups (e : FrameCols) (code : C) (d : Expr) : M Expr := do
  let g ← setup
  let args := #[toExpr false,e.sem,code.sem,d]
  let x ← groups (ap ``BackAt (#[g] ++ args)) 0 fun s n => do
    let h ← back false (← slice e s n) (← code.drop s n) d
    return ap ``Back.slice (#[g,N n] ++ args ++ #[N s,h])
  return ap ``Back.combine (#[g,code.N] ++ args ++ #[x.proof])

end OAI.Tactic.FiniteModel.Emitter
