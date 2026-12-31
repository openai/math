module

public import OAI.Tactic.FiniteModel.Emitter.Basic
public import OAI.Tactic.FiniteModel.Front.Emit
public import OAI.Tactic.FiniteModel.Ground.GroundingPages

/-! Shared setup and access lemmas. -/

public meta section
namespace OAI.Tactic.FiniteModel.Emitter
open Lean SIMD Ground

structure Session where
  ns : Name
deriving Inhabited

namespace Session

def setupName (s : Session) := s.ns.str "setup"
def lotsName (s : Session) := s.ns.str "lots"
def rule (s : Session) (id : Nat) := s.ns.str s!"rule{id}"
def symbol (s : Session) (id : Nat) := s.ns.str s!"symbol{id}"
def page (s : Session) (id : Nat) := s.ns.str s!"page{id}"
def job (s : Session) (id : Nat) := s.ns.str s!"job{id}"

def setup (s : Session) := mkConst s.setupName
def lots (s : Session) := mkConst s.lotsName
def input (s : Session) := mkConst (s.ns.str "input")
def output (s : Session) := mkConst (s.ns.str "output")
def goal (s : Session) := mkConst (s.ns.str "goal")

end Session

def subName (name : Name) := name.str "sub"

private partial def theoryProofs (root cur proof : Expr) : CoreM Unit := do
  let type := ap ``Low.Sub #[root,cur]
  if let some name := cur.constName? then
    discard <| thm (subName name) type proof
  else
    let_expr Low.join a b := cur | throwError "expected Low.join"
    let h ← auxThm type proof
    theoryProofs root a (ap ``thereLeft #[root,a,b,h])
    theoryProofs root b (ap ``thereRight #[root,a,b,h])

private structure Read where
  name : Name
  args : Array Expr
  proof : Expr

private structure Node where
  start : Nat
  reg : Expr
  pages : Array Read
deriving Inhabited

private def node (start : Nat) (reg : Expr) (pages : Array Read) : CoreM Node :=
  return ⟨start, ← auxDef (mkConst ``Registry) reg, pages⟩

private def one (s : Session) (b : Bin) : CoreM Node := do
  let id ← b.u
  let k ← b.u
  if k > 30 then throwError "oversized page"
  let tag ← b.u
  let n ← b.u
  let w ← b.u
  let a ← auxDef (ty w) (← b.col n w)
  let args := #[N id,N w,N k,N tag,N n,a]
  node (tag*2^k) (ap ``pageReg #[N id,N w,N k,N n,a])
    #[⟨s.page id,args,ap ``reads (args.push ok)⟩]

private def join (l r : Node) : CoreM Node := do
  let args := #[N r.start,l.reg,r.reg]
  let up (name : Name) (p : Read) := { p with proof := ap name (args ++ p.args ++ #[p.proof,ok]) }
  node l.start (ap ``splitReg args)
    (l.pages.map (up ``readsLeft) ++ r.pages.map (up ``readsRight))

def registry (s : Session) (path : String) : CoreM Unit :=
  withDeclNameForAuxNaming (s.ns.str "registry") <| withExporting do
    let b ← Bin.open path
    b.version
    let n ← b.u
    let lots ← auxDef (ty 32) (← b.col n 32)
    discard <| Tables.define s.lotsName (ty 32) (ap ``Col.get #[N 32,N n,lots])
    let count ← b.u
    if count == 0 then throwError "empty registry"
    let root ← combineM (← (Array.range count).mapM fun _ => one s b) join
    b.check

    for p in root.pages do
      discard <| thm p.name (ap ``Reads (#[root.reg] ++ p.args)) p.proof

    let name := s.ns.str "theory"
    let t := mkConst name
    theoryProofs t (← val name) (ap ``Here #[t])
    discard <| Tables.define s.setupName (mkConst ``Setup) (ap ``Setup.mk #[t,root.reg])

end OAI.Tactic.FiniteModel.Emitter
