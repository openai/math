module

public import OAI.Tactic.FiniteModel.Front.LowerCore

/-! Lower a schema to external code and to low theory, proving the transfer. -/

public meta section
namespace OAI.Tactic.FiniteModel.Front.Lower
open Lean Meta SIMD

partial def tree {α : Type _} [Inhabited α] (join : Nat → α → α → α) (xs : Array α) : α :=
  go 0 xs.size
where
  go (a b : Nat) : α :=
    if b ≤ a + 1 then xs[a]!
    else
      let k := (a+b)/2
      join k (go a k) (go k b)

def pred (c : Ctx) (a : Sym) : Expr :=
  a.params.foldr (fun p e => pf ``Pull.take #[c.s,p.d.type,p.codec,p.bind e])
    (pf ``Pull.done #[c.s,c.bind a.atom])

def setup (r : Builder) (c : Ctx) (h : High) : MetaM Setup := do
  let preds := h.syms.map (pred c)
  let x := tree (fun k a b => pf ``Pull.node #[c.s,N k,a,b])
    (preds.map (fun p => pf ``Pull.leaf #[c.s,p]))
  -- Abstract the whole tree once to save repeated traversals.
  let params := #[c.s,c.x]
  let model := mkAppN (← mkLambdaFVars params x) params
  return ⟨r,c,preds,model⟩

structure Entry where
  low : Expr
  proof : Expr
deriving Inhabited

def rigid (u : Setup) (id : Nat) (a : Sym) : MetaM (Code.Sym × Entry) :=
  withHere u a.params fun h => do
    let g ← h.val a.rigid
    let p := u.preds[id]!
    let k ← mkLambdaFVars #[h.scope.arg] (← params h g p 0 h.scope.bindings.toList)
    let low := pf ``Low.rigidity #[N id,g.tm]
    let proof := pf ``Pull.rigid (u.sm ++ #[g.tm,N id,p,u.pick id,k])
    return (⟨a.name?,layout a.params,g.toBits,a.rule?⟩,⟨low,proof⟩)
where
  params (h : Here) (g : Scalar) (pred : Expr) (off : Nat) : List Binding → MetaM Expr
    | [] => pure <| pf ``Pull.rigidDone
        #[h.s,h.scope.arg,g.tm,N off,pred.appArg!,g.high,g.proof,a.proof]
    | b::bs => do
      let d := pred.appArg!
      let tail ← params h g (d.beta #[b.p.f]) (off + b.p.w) bs
      return pf ``Pull.rigidParam #[h.s,h.scope.arg,g.tm,N off,b.p.d.type,b.p.codec,d,
        ← mkLambdaFVars #[b.p.f,b.proof] tail]

def rule (u : Setup) (r : Rule) : MetaM (Code.Rule × Entry) := do
  try
    withHere u r.params fun h => do
      let g ← h.val r.guard
      let bounds ← h.bounds r.range
      let head ← r.head.mapM (lit h)
      let d ← body h r.body
      let arg := h.scope.arg
      let vars := u.sm.push arg
      let p := u.ctx.bind d.high
      let (f,conc,k) := match head with
        | none =>
          let w := toExpr r.want
          (pf ``Low.Face.plain #[w],pf ``Low.Quant #[h.s,w,p],
            pf ``Pull.plain (vars ++ #[w,d.low,p,d.proof]))
        | some a =>
          let q := u.ctx.bind a.high
          (pf ``Low.Face.head #[a.low],pf ``Pull.Bidi #[h.s,q,p],
            pf ``Pull.head (vars ++ #[a.low,d.low,p,q,a.proof,d.proof]))
      let (lo,hi,n,extra) := match bounds with
        | none =>
          let ix := fun i => tm ``Tm.lit #[N 24,N i]
          (ix 0,ix (2^24-1),``Pull.anytime,#[])
        | some (a,b) =>
          (a.tm,b.tm,``Pull.during,#[a.high,b.high,a.proof,b.proof])
      let fields := #[g.tm,lo,hi,f,d.low]
      let low := pf ``Low.Rule.mk fields
      let harg := pf n (vars ++ fields ++ #[g.high,conc,g.proof,k] ++ extra ++ #[r.proof])
      let harg ← h.scope.bindings.foldrM (init := harg) fun b tail => do
        return pf ``Pull.param (vars ++ #[low,N b.off,b.p.d.type,b.p.codec,
          ← mkLambdaFVars #[b.p.f,b.proof] tail])
      let code : Code.Rule :=
        ⟨r.name?,layout r.params,g.toBits,codeBounds bounds,r.want,head.map (·.code),d.code⟩
      return (code,⟨pf ``Low.rule #[low],← mkLambdaFVars #[arg] harg⟩)
  catch e => throwError "at rule {r.name?.getD .anonymous}: {e.toMessageData}"

def query (u : Setup) (t : Entry) (q : Query) : MetaM (Code.Query × Entry) := do
  let n ← Reify.readNat (pf ``BitVec.toNat #[N 32,q.n])
  withMain none #[q.row] fun s => do
    let r := q.row
    let h ← here u s
    let lot ← h.val q.lot
    let ix ← h.val q.ix
    let keep ← h.val q.keep
    let d ← body (← here u { s with lot := u.lot, hasLot := true }) q.body
    let fields := #[lot.tm,ix.tm,keep.tm,d.low]
    let low := pf ``Low.Query.mk (#[N n] ++ fields)
    let args := u.sm ++ #[q.n] ++ fields
    let high := #[q.lot,q.ix,q.keep,u.ctx.bind q.target]
    let row := pf ``Pull.connect (args ++ #[s.arg] ++ high ++
      #[u.ctx.bind d.high,lot.proof,ix.proof,keep.proof,d.proof,u.ctx.bind q.proof])
    let k ← mkLambdaFVars #[s.arg,r.f,s.bindings.back!.proof] row
    -- Proof here: Claim t q → Stage.Check ...
    let proof := pf ``Pull.query (args ++ high.map r.bind ++ #[k,t.low,t.proof])
    return (⟨n,lot.toBits,ix.toBits,keep.toBits,d.code⟩,⟨low,proof⟩)

/-- Optionally name leaf theories via definitions. -/
abbrev Alias := String → Nat → Expr → MetaM Expr

def run (r : Builder) (c : Ctx) (h : High) (name : Alias) :
    MetaM (Code.Schema × Expr × Option Entry) := do
  let u ← setup r c h
  let (syms,ts) := (← h.syms.mapIdxM (rigid u)).unzip
  let (rules,tr) := (← h.rules.mapM (rule u)).unzip
  let leaf (tag : String) (id : Nat) (e : Entry) : MetaM Entry :=
    return { e with low := ← name tag id e.low }
  let join _ (a b : Entry) : Entry :=
    ⟨pf ``Low.join #[a.low,b.low],
      pf ``Pull.theory (u.sm ++ #[a.low,b.low,a.proof,b.proof])⟩
  let t := tree join ((← ts.mapIdxM (leaf "symbol")) ++ (← tr.mapIdxM (leaf "rule")))
  let q ← h.query.mapM (query u t)
  return (⟨syms,rules,q.map (·.1)⟩,t.low,q.map (·.2))

def schema (r : Builder) (c : Ctx) (h : High) : MetaM Code.Schema :=
  return (← run r c h (fun _ _ => pure)).1

end OAI.Tactic.FiniteModel.Front.Lower
