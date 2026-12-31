module

public import OAI.Tactic.FiniteModel.Front.Read
public import OAI.Tactic.FiniteModel.Pull.FrontTransfer

/-! Lower pure expressions by the SIMD reifier. -/

public meta section
namespace OAI.Tactic.FiniteModel.Front
open Lean Meta SIMD Reify

namespace Code

abbrev Layout := Array (Name × Nat)

structure Lit where
  id : Nat
  neg : Bool
  arg : Bits

inductive D where
  | lit (l : Lit)
  | or (a b : D)
  | guard (g : Bits) (a : D)
  | loop (w : Nat) (bounds : Option (Bits × Bits)) (a : D)

structure Sym where
  name? : Option Name
  params : Layout
  rigid : Bits
  rule? : Option Nat

structure Rule where
  name? : Option Name
  params : Layout
  guard : Bits
  rg : Option (Bits × Bits)
  want : Bool
  head : Option Lit
  body : D

structure Query where
  n : Nat
  lot : Bits
  ix : Bits
  keep : Bits
  body : D

structure Schema where
  syms : Array Sym
  rules : Array Rule
  query : Option Query

end Code

def layout (ps : Array Param) : Code.Layout :=
  ps.map fun p => (p.d.userName.eraseMacroScopes,p.w)

namespace Lower

abbrev Builder := Reify.Context → MetaM Reifier

structure Binding where
  p : Param
  var : Expr
  proof : Expr
  off : Nat
deriving Inhabited

structure Scope where
  lot : Expr
  hasLot : Bool
  arg : Expr
  idx : Expr
  bindings : Array Binding

def var := mkConst ``Low.Var
def lut := mkConst ``Low.Lut

def tm (n : Name) (args : Array Expr) : Expr :=
  pf n (#[var,lut] ++ args)

def Scope.env (s : Scope) := pf ``Low.Env.mk #[s.lot,s.arg,s.idx]

def getReifier (r : Builder) (s : Scope) : MetaM Reifier :=
  let env := s.env
  let sem : Semantics := ⟨var,lut,pf ``Low.vars #[env],mkConst ``Low.luts⟩
  r {
    toSemantics := sem
    custom? := fun _ e => do
      if s.hasLot && e == s.lot then
        return some (← mkDefEqVar sem e (mkConst ``Low.Var.lot))
      if e.isFVar then
        for b in s.bindings do
          if e == b.p.f then
            return some {
              w := b.p.w
              tm := tm ``Tm.var #[mkRawNatLit b.p.w,b.var]
              kind := .data b.p.d.type b.p.codec
              proof := b.proof
            }
      return none
    mkLookup := fun table _ => mkAppM ``Low.lookup #[table]
  }

variable {α : Type}

def withMain (lot : Option Expr) (ps : Array Param) (k : Scope → MetaM α) : MetaM α :=
  withExistingLocalDecls (ps.toList.map (·.d)) <|
  withLocalDeclD `arg (mkConst ``Nat) fun arg =>
    let zero := pf ``BitVec.ofNat #[mkRawNatLit 32,mkRawNatLit 0]
    go ⟨lot.getD zero,lot.isSome,arg,mkRawNatLit 0,#[]⟩ 0 ps.toList
where
  go (s : Scope) (offset : Nat) : List Param → MetaM α
    | [] => k s
    | p::ps =>
      let ty := pf ``Low.HasParam #[p.d.type,p.codec,s.arg,mkRawNatLit offset,p.f]
      let v := pf ``Low.Var.piece #[mkRawNatLit p.w,mkRawNatLit offset]
      withLocalDeclD `hp ty fun h =>
        go { s with bindings := s.bindings.push ⟨p,v,h,offset⟩ } (offset + p.w) ps

def withLoop (s : Scope) (p : Param) (k : Scope → MetaM α) : MetaM α :=
  withExistingLocalDecls [p.d] <|
  withLocalDeclD `idx (mkConst ``Nat) fun idx =>
    let ty := pf ``Low.HasIdx #[p.d.type,p.codec,idx,p.f]
    let v := pf ``Low.Var.idx #[mkRawNatLit p.w]
    withLocalDeclD `hi ty fun h =>
      k { s with idx, bindings := s.bindings.push ⟨p,v,h,0⟩ }

def empty : Bits := ⟨0, tm ``Tm.lit #[mkRawNatLit 0,mkRawNatLit 0]⟩

def cons (x xs : Bits) : Bits :=
  ⟨xs.w + x.w, tm ``Tm.app #[mkRawNatLit xs.w,mkRawNatLit x.w,xs.tm,x.tm]⟩

abbrev N := mkRawNatLit

structure Setup where
  build : Builder
  ctx : Ctx
  preds : Array Expr
  model : Expr

def Setup.sm (u : Setup) : Array Expr := #[u.ctx.s,u.model]
def Setup.lot (u : Setup) : Expr := pf ``Stage.lot #[u.ctx.s]
def Setup.pick (u : Setup) (id : Nat) : Expr :=
  pf ``Pull.pick #[u.ctx.s,u.preds[id]!]

structure Here where
  u : Setup
  scope : Scope
  reify : Reifier

def here (u : Setup) (s : Scope) : MetaM Here :=
  return ⟨u,s,← getReifier u.build s⟩

def withHere (u : Setup) (ps : Array Param) (k : Here → MetaM α) : MetaM α :=
  withMain u.lot ps fun s => do k (← here u s)

def Here.s (h : Here) := h.u.ctx.s
def Here.env (h : Here) := h.scope.env

def Here.body (h : Here) (n : Name) (xs : Array Expr) : Expr :=
  pf n (h.u.sm ++ #[h.env] ++ xs)

structure Scalar extends Bits where
  high : Expr
  proof : Expr

def Here.val (h : Here) (e : Expr) : MetaM Scalar := do
  let b ← h.reify e
  if b.tm.hasFVar || b.tm.hasMVar then
    throwError "open word for {e}"
  return ⟨b.toBits,e,b.proof⟩

def Here.bounds (h : Here) (bs : Option Bounds) : MetaM (Option (Scalar × Scalar)) :=
  bs.mapM fun (a,b) => return (← h.val a,← h.val b)

def codeBounds (bs : Option (Scalar × Scalar)) :=
  bs.map fun (a,b) => (a.toBits,b.toBits)

structure Both (α : Type) where
  code : α
  low : Expr
  high : Expr
  proof : Expr

def reach (h : Here) (pred : Expr) : List Scalar → (Bits × Expr × Expr)
  | [] =>
    -- Decoder finished; recover slot predicate.
    let f := pred.appArg!
    (empty,f,pf ``Pull.reachDone #[h.s,h.env,f])
  | a::xs =>
    let d := pred.appArg!
    let (tail,f,k) := reach h (d.beta #[a.high]) xs
    let tyCodec := pred.appFn!.getAppArgs.extract 1 3
    let proof := pf ``Pull.reachTake (#[h.s,h.env] ++ tyCodec ++
      #[d,a.high,f,N tail.w,tail.tm,a.tm,a.proof,k])
    (cons a.toBits tail,f,proof)

def lit (h : Here) (l : Lit) : MetaM (Both Code.Lit) := do
  let pred := h.u.preds[l.id]!
  let (t,f,k) := reach h pred (← l.args.mapM h.val).toList
  let id := N l.id
  let neg := toExpr l.neg
  let low := pf ``Low.Lit.mk #[id,neg,N t.w,t.tm]
  let high := signed (f.beta #[h.u.ctx.i]) l.neg
  let proof := h.body ``Pull.litVal #[id,neg,pred,f,N t.w,t.tm,h.u.pick l.id,k]
  return ⟨⟨l.id,l.neg,t⟩,low,high,proof⟩

def body (h : Here) : D → MetaM (Both Code.D)
  | .lit l => do
    let a ← lit h l
    return ⟨.lit a.code,pf ``Low.D.lit #[a.low],a.high,
      h.body ``Pull.litBody #[a.low,h.u.ctx.bind a.high,a.proof]⟩
  | .or a b => do
    let x ← body h a
    let y ← body h b
    return ⟨.or x.code y.code,pf ``Low.D.or #[x.low,y.low],mkOr x.high y.high,
      h.body ``Pull.orBody #[x.low,y.low,h.u.ctx.bind x.high,h.u.ctx.bind y.high,x.proof,y.proof]⟩
  | .guard g a => do
    let k ← h.val g
    let x ← body h a
    return ⟨.guard k.toBits x.code,pf ``Low.D.guard #[k.tm,x.low],mkAnd g x.high,
      h.body ``Pull.guardBody #[k.tm,x.low,g,h.u.ctx.bind x.high,k.proof,x.proof]⟩
  | .loop p bs a => do
    let both ← h.bounds bs
    withLoop h.scope p fun s => do
      let x ← body (← here h.u s) a
      let f := p.bind (h.u.ctx.bind x.high)
      let k ← mkLambdaFVars #[p.f,s.idx,s.bindings.back!.proof] x.proof
      let w := N p.w
      let (r,proof) := match both with
        | none =>
          (pf ``Low.Range.full #[w],h.body ``Pull.loopBody #[p.d.type,p.codec,x.low,f,k])
        | some (l,u) =>
          (pf ``Low.Range.pair #[w,l.tm,u.tm],
           h.body ``Pull.rangeBody #[w,l.tm,u.tm,x.low,l.high,u.high,f,l.proof,u.proof,k])
      return ⟨.loop p.w (codeBounds both) x.code,pf ``Low.D.loop #[w,r,x.low],
        loopExpr p bs x.high,proof⟩

end Lower
end OAI.Tactic.FiniteModel.Front
