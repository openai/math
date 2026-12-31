module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Waterfall.Poly

/-!
# Waterfall sign certificates via Horner reduction
-/

public meta section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Waterfall

open Lean Meta

/-- Cap exponent at a constant lower bound (and cap further, even
 to zero, if already multiplying it by a large scalar coefficient). -/
def cap (m : ℕ) (a y : Poly) : Option (ℕ × Expr) := do
  let .const q := y | none
  if q ≤ 1 then none else
    let bits :=
      match a with
      | .const r => r.num.natAbs.log2 - r.den.log2
      | _ => 0
    let k := if 2048 ≤ bits then 0 else (2048 - bits) / (q.num.natAbs.log2 + 1) + 1
    if m ≤ k then none else
      some (k, Poly.frac q fun n d => useThm ``rat_one_le #[n, d, yes])

def lower? (b : Box) (m : ℕ) (a : Poly) : M (Option (Out × Option Expr)) := do
  let n := mkNatLit m
  if let some ⟨y, h⟩ := b.lo then
    let pos k (z : Poly) hz := b.loPos.map fun hp => useThm ``powered_pos #[y.v, k, z.v, hp, hz]
    if let some (k, hk) := cap m a y then
      let ⟨z, hz⟩ ← pow y k
      return some (⟨z, useThm ``lower_cap #[b.x, n, mkNatLit k, y.v, z.v, h, hk, yes, hz]⟩,
        pos (mkNatLit k) z hz)
    if m == 1 then
      return some (⟨y, useThm ``lower_one #[b.x, y.v, h]⟩, b.loPos)
    if let some hy := b.loNN then
      if !y.isZero then
        let ⟨z, hz⟩ ← pow y m
        return some (⟨z, useThm ``lower_pow #[b.x, n, y.v, z.v, h, hy, hz]⟩,
          pos n z hz)
  return b.nn.map fun hx => (⟨0, useThm ``lower_zero #[b.x, n, hx]⟩, none)

def upper? (b : Box) (m : ℕ) : M (Option Out) := do
  let some ⟨y, h⟩ := b.hi | return none
  if m == 1 then
    return some ⟨y, useThm ``upper_one #[b.x, y.v, h]⟩
  let some hx := b.nn | return none
  let ⟨z, hz⟩ ← pow y m
  return some ⟨z, useThm ``upper_pow #[b.x, mkNatLit m, y.v, z.v, h, hx, hz]⟩

def cut? (b : Box) (i j : Int) (n : Expr) : Option Expr := do
  if j == 0 then return useThm ``cut_affine #[b.x, mkIntLit i, n, intRefl i]
  if j < 0 then return useThm ``cut_pos #[b.x, mkIntLit i, mkIntLit j, n, ← b.pos, intRefl i]
  return useThm ``cut_nat #[b.x, mkIntLit i, mkIntLit j, n, ← b.nn, yes, intRefl i]

/-- Horner attempt dropping the leading exponent to j,
difference m. -/
private structure Step where
  p : Poly
  dir : Bool
  idx : Nat
  b : Box
  j : Int
  m : Nat
  a : Poly
  r : Poly

private abbrev Attempt := ExceptT Trouble M
private abbrev Query := Poly → Bool → M Answer

private def bad {α : Type} (p : Poly) (msg : String) : Attempt α :=
  throwThe Trouble ⟨msg, [(p, "stuck")]⟩

private def ask (msg : String) (p : Poly) (a : Answer) : Attempt Cert :=
  match a with
  | .ok c => pure c
  | .error t => throwThe Trouble { t with trail := (p, msg) :: t.trail }

/-- Endpoint, strictness obtained, proof of `Aim` for this (or dull). -/
private structure Branch where
  point : Out
  pos : Option Expr
  strict : Bool
  pf : Bool → Expr

private def Step.branch (s : Step) (query : Query) (lo : Bool) : Attempt Branch := do
  let point? ←
    if lo then lower? s.b s.m s.a
    else pure ((← upper? s.b s.m).map (·, none))
  let some (⟨y, hy⟩, pos) := point? | bad s.p (if lo then "need lower" else "need upper")
  let ⟨c, hc⟩ ← mul y s.a
  let ⟨p, hp⟩ := cons s.b.x s.idx s.j c 0
  let ⟨q, hq⟩ ← add p s.r
  let ⟨strict, h⟩ ← ask (if lo then "lower" else "upper") s.p (← liftM <| query q s.dir)
  let d := toExpr s.dir
  let pf (w : Bool) :=
    useThm ``test #[d, toExpr w, s.b.x, mkIntLit s.j, s.a.v, s.r.v, y.v, c.v, p.v, q.v,
      hc, hp, hq, if w == strict then h else useThm ``dull #[d, q.v, h]]
  return ⟨⟨y, hy⟩, pos, strict, pf⟩

private def leading (dir : Bool) (b : Box) (nn : Expr) (i : Int) (a : Poly) (c : Cert) : Cert :=
  let d := toExpr dir
  let w := toExpr c.strict
  if let some pos := b.pos then
    ⟨c.strict, useThm ``tint_node_pos #[d, w, b.x, mkIntLit i, a.v, pos, c.pf]⟩
  else
    ⟨false, useThm ``tint_node #[d, w, b.x, mkIntLit i, a.v, nn, c.pf]⟩

/-- Cheap certificate if all terms already have the right sign. -/
private partial def plain (p : Poly) (dir : Bool) : M (Option Cert) := do
  if let some c := (← get).plains[(p, dir)]? then return c
  let c ← withIncRecDepth (step p dir)
  modify fun s => { s with plains := s.plains.insert (p, dir) c }
  return c
where
  step (p dir) := do
    let d := toExpr dir
    match p with
    | .const q =>
      if q == 0 then return some ⟨false, useThm ``tint_zero #[d]⟩
      if decide (q > 0) == dir then
        let f := if dir then ``tint_pos else ``tint_neg
        return some ⟨true, Poly.frac q fun n e => useThm f #[n, e, yes]⟩
      return none
    | .node _ x idx i a r =>
      let b ← box idx
      let some nn := b.nn | return none
      let some ca ← plain a dir | return none
      let t := leading dir b nn i a ca
      if r.isZero then return some t
      let some u ← plain r dir | return none
      return some ⟨t.strict || u.strict, useThm ``tint_cons
        #[d, toExpr t.strict, toExpr u.strict, x, mkIntLit i, a.v, r.v, t.pf, u.pf]⟩

private inductive Choice
  | via (lo : Bool) (c : Cert)
  | tail (c : Cert)
  | both

private def Step.choose (s : Step) (query : Query) : Attempt Choice := do
  -- If both endpoints coincide we can often skip coefficient analysis.
  if let (some l, some u) := (s.b.lo, s.b.hi) then
    if l.p == u.p && (s.m == 1 || s.b.loNN.isSome) && (cap s.m s.a l.p).isNone then
      return .both
  if let some c ← plain s.a s.dir then return .via true c
  if let some c ← plain s.a !s.dir then return .via false c
  if s.b.loPos.isSome then
    if let some c ← plain s.r !s.dir then return .tail c
  let a ← liftM (query s.a s.dir)
  if s.b.hi.isNone then return .via true (← ask "coefficient (no upper)" s.p a)
  if let .ok c := a then return .via true c
  if let .ok c ← liftM (query s.a !s.dir) then return .via false c
  return .both  -- unknown sign: take both branches

/-- Certificate of `Center`. -/
private def Step.prove (s : Step) (query : Query) : Attempt Cert := do
  let d := toExpr s.dir
  let x := s.b.x
  let j := mkIntLit s.j
  let n := mkNatLit s.m
  match ← s.choose query with
  | .via lo c =>
    let ⟨⟨y, hy⟩, _, w, f⟩ ← s.branch query lo
    return ⟨w, useThm (if lo then ``via_lower else ``via_upper)
      #[d, toExpr w, x, j, s.a.v, s.r.v, n, y.v, toExpr c.strict, c.pf, hy, f w]⟩
  | .tail c =>
    let ⟨⟨y, hy⟩, some hp, w, f⟩ ← s.branch query true | bad s.p "missing positivity"
    return ⟨w, useThm ``via_tail #[d, toExpr w, x, j, s.a.v, s.r.v, n, y.v,
      toExpr c.strict, c.pf, hy, hp, f w]⟩
  | .both =>
    let ⟨⟨l, hl⟩, _, wl, fl⟩ ← s.branch query true
    let ⟨⟨u, hu⟩, _, wu, fu⟩ ← s.branch query false
    let w := wl && wu
    return ⟨w, useThm ``via_both #[d, toExpr w, x, j, s.a.v, s.r.v, n, l.v, u.v, hl, hu, fl w, fu w]⟩

private def attempt (query : Query) (p : Poly) (dir : Bool) : Attempt Cert := do
  let d := toExpr dir
  if let some c ← plain p dir then return c
  match p with
  | .const _ => bad p "wrong sign at constant"
  | .node _ x idx i a r =>
    let b ← box idx
    if r.isZero then
      let some nn := b.nn | bad p "need nonneg atom"
      return leading dir b nn i a (← ask "factor" p (← liftM (query a dir)))
    let j := (uncons x idx r).1
    let m := (i-j).toNat
    let n := mkNatLit m
    let some hx := cut? b i j n | bad p "need nonneg atom"
    let ⟨w, h⟩ ← Step.prove ⟨p, dir, idx, b, j, m, a, r⟩ query
    return ⟨w, useThm ``tint_horner #[d, toExpr w, x, mkIntLit i, mkIntLit j, a.v, r.v, n, hx, h]⟩

partial def query (p : Poly) (dir : Bool) : M Answer := do
  if let some a := (← get).signs[(p, dir)]? then return a
  let a ← withIncRecDepth (attempt query p dir).run
  modify fun s => { s with signs := s.signs.insert (p, dir) a }
  return a

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Waterfall
