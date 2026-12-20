module

public meta import OAI.NumberTheory.RankCircuits.Trop.Magnitude

/-!
Linear consistency check at a candidate assignment of valuations.

Uncommitted variables are provisionally zero (others satisfy their
sign constraints). Check compatibility with linear rows: at each
magnitude level, can the variables at this level be nonzero with the
required signs, setting lower levels to zero and larger levels free?

We use two types of conflict certificates:
* LP infeasible even ignoring nonvanishing on unknown-sign variables.
* Some variable forced to zero even ignoring sign constraints.

This suffices since finitely many proper hyperplanes cannot cover a
relatively open cone.

When potential conflicts compete, it can help to prioritize exact
conflicts (no magnitude comparisons needed), then conflicts that let
us draw a conclusion of the form "one of these terms occurring
directly in input magnitude constraints has to be larger".
-/

public meta section

namespace OAI.NumberTheory.RankCircuits.Tropic.Linear

open Lean

def init (p : Problem) : Table :=
  p.lin.foldl (init := Table.init p.vars.size) (fun t r => t.push r.row)

/-- A tableau row exhibiting a linear dependency incompatible with
the candidate's signs/magnitudes. -/
structure Witness where
  signed : Bool
  target : Nat × Int
  row : Row

private structure Requirement where
  box : Array Box
  unsigned : Array Nat

private def levels (p : Problem) (v : Valuation) : Nat × Array Nat := Id.run do
  let mut ids := #[]
  for x in p.vars do
    if p.sat.holds x.nz then ids := ids.push x.idx
  if !v.levels.isEmpty then ids := ids.mergeSort (fun i j => v.cmp i j != .gt)
  let mut n := 0
  let mut last := 0
  let mut groups := Array.replicate p.vars.size 0
  for i in ids do
    if n == 0 || v.cmp last i != .eq then n := n+1
    last := i
    groups := groups.set! i n
  return (n,groups)

-- level 0 request: exact conflict.
private def require (boxes : Array Box) (slacks : Array Box)
    (hot : Std.HashSet Nat) (passive : Array Bool) (groups : Array Nat) (level : Nat) (full : Bool) :
    Requirement := Id.run do
  let mut box := #[]
  let mut us := #[]
  for i in [:groups.size] do
    let j := groups[i]!
    let b := boxes[i]!
    if level == 0 || level == j then
      if let .free := b then
        if j != 0 then us := us.push i
      box := box.push b
    else if level < j || passive[i]! then box := box.push .free
    else if full || hot.contains i then box := box.push .fixed
    else
      box := box.push (match b with | .side m _ => .side m false | _ => b)
  return ⟨box ++ slacks, us⟩

private def check (req : Requirement) (t : Table) : CoreM (Option Witness × Table) := do
  let (r,t) ← t.solve req.box
  if let some cert := r then
    let target := (cert.find? (fun p => req.box[p.1]!.tight)).get!
    return (some ⟨true,target,cert⟩,t)
  if req.unsigned.isEmpty then return (none,t)
  let t := t.isolate req.box
  for i in req.unsigned do
    let s := t.get i
    if !s.isEmpty && s.all (fun p => p.1 == i || req.box[p.1]!.pinned) then
      return (some ⟨false,(i,Row.coeff i s),s⟩,t)
  return (none,t)

def witness? (p : Problem) (v : Valuation) (t : Table) : CoreM (Option Witness × Table) := do
  if p.lin.isEmpty then return (none,t)
  let (n,groups) := levels p v
  let boxes := p.vars.map (·.box p.sat)
  let slack := Array.replicate p.lin.size Box.fixed
  let test level full := check (require boxes slack p.hot p.passive groups level full)
  let (w,t) ← test 0 false t
  if w.isSome then return (w,t)
  let mut table := t
  for full in [false,true] do
    if full || !p.hot.isEmpty then
      for j in [:n] do
        let (w,t) ← test (n-j) full table
        if w.isSome then return (w,t)
        table := t
  return (none,table)

private def zeroCert (row : LinearRow) : Builder Cert := do
  let c ← read
  match row with
  | .zero x pr =>
    let a ← locate x.e
    return ⟨a.code,mkApp (a.useAt (c.withBasis ``Lin.rz)) pr⟩
  | .eq x y pr =>
    let a ← locate x.e
    let b ← locate y.e
    let th := c.withBasis ``Lin.req |> a.useAt |> b.useAt
    return ⟨a.code.plus b.code.swap,mkApp th pr⟩
  | .add x y z pr =>
    let a ← locate x.e
    let b ← locate y.e
    let d ← locate z.e
    let th := c.withBasis ``Lin.radd |> a.useAt |> b.useAt |> d.useAt
    return ⟨(a.code.plus b.code).plus d.code.swap,mkApp th pr⟩
  | .scale x y n m pr =>
    let a ← locate x.e
    let b ← locate y.e
    let th := c.withBasis ``Lin.rscale |> a.useAt |> b.useAt
    let code := (a.code.times n).plus (b.code.times m).swap
    return ⟨code,mkApp3 th (mkRawNatLit n) (mkRawNatLit m) pr⟩

private inductive Via where
  | good | small | promo

private structure Term where
  coeff : Int
  x : Var
  via : Via

private structure Recipe where
  signed : Bool
  t : Var
  coeff : Int
  rows : Array (LinearRow × Int)
  terms : Array Term

private def prove (r : Recipe) (hyps : Array Expr) : Builder Expr := do
  let c ← read
  let zeros ← r.rows.mapM fun (row,k) => do
    let z ← zeroCert row
    -- Subtract participating equations with coefficients given by slacks.
    let z := if 0 < k then z.neg (c.withBasis ``Lin.rzNeg) else z
    return z.times (c.withBasis ``Lin.rzTimes) k.natAbs
  let z := (Cert.fold? (c.withBasis ``Lin.rzPlus) zeros).get!
  let th n := mkApp2 (c.withBasis n) (atomBool r.signed) r.t.e
  let mut parts := #[{ z with proof := z.args (th ``Lin.ofZero) }]
  for term in r.terms, hyp in hyps do
    let a ← locate term.x.e
    let m : Bool := term.coeff < 0
    let rule := match term.via with
      | .good => th ``Lin.ofGood
      | .small => th ``Lin.ofSmall
      | .promo => mkApp (c.withBasis ``Lin.ofNotPromo) r.t.e
    let cert : Cert :=
      ⟨a.code.signed m,mkApp (a.useAt (mkApp rule (atomBool m))) hyp⟩
    parts := parts.push (cert.times (th ``Lin.times) term.coeff.natAbs)
  let d := (Cert.fold? (th ``Lin.plus) parts).get!
  let target ← locate r.t.e
  let minus : Bool := 0 < r.coeff
  let times := (target.code.signed minus).times r.coeff.natAbs
  let check ← (d.code.plus times.swap).check
  let rule := mkApp (th ``Lin.finish) (atomBool minus) |> target.toCert.args |> d.args
  return mkApp3 rule (mkRawNatLit (r.coeff.natAbs-1)) check hyps.back!

open Input in
private def termHyp (signed : Bool) (t x : Var) (m : Bool) : M (Via × Lit) := do
  let good := x.good signed m
  if (← get).sat.holds good then return (.good,good)
  if !signed || (← get).sat.holds (x.weak (!m)) then
    return (.small,(← cmp (← get).unitScale t x).flip)
  else return (.promo,(← promo m t x).flip)

/-- Assert the clause. Unless already unit/conflicting, decide to promote
the first available term (revisable by CDCL). -/
def assertWitness (w : Witness) : Input.M Unit := do
  let t := (← get).vars[w.target.1]!
  let mut prem := #[]
  let mut terms := #[]
  let mut rows := #[]
  for (i,k) in w.row do
    if i == t.idx then continue
    if i < (← get).vars.size then
      let x := (← get).vars[i]!
      let (via,hyp) ← termHyp w.signed t x (k < 0)
      prem := prem.push hyp
      terms := terms.push { x, coeff := k, via }
    else rows := rows.push ((← get).lin[i-(← get).vars.size]!,k)
  prem := prem.push (t.good w.signed (0 < w.target.2)).flip
  let recipe : Recipe := ⟨w.signed,t,w.target.2,rows,terms⟩
  Input.clause ((← get).clause prem (prove recipe))
  let opts := prem.filter (← get).sat.unassigned
  if opts.size ≥ 2 then
    modify fun p => { p with sat := p.sat.decide opts[0]!.flip }

end OAI.NumberTheory.RankCircuits.Tropic.Linear
