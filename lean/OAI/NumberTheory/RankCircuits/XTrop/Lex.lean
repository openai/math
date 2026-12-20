module

public meta import OAI.NumberTheory.RankCircuits.XTrop.Alias
public meta import OAI.NumberTheory.RankCircuits.XTrop.Logs

/-!
Exact linear theory on signed valuations (different from Logs,
theory of multiplicative constraints on the valuations).

Each expression is a linear combination of moments. As in trop,
LP at one magnitude level will detect violated tropical constraints
from (possibly non-obvious) rational linear dependencies.

Given tentative valuation of each bridge term, we can process magnitude
levels in descending order:
* all lower terms must be zero on this level;
* terms here should be nonzero of the required sign (if given);
* higher terms are free.

We use the lexicographic solver in LP to test all levels at once.
And also try a weaker condition where we don't pin all lower terms
(just a subset in view, and for others keep sign requests).
The point is to get clauses forcing promotions -- like tropical-geometry
"bend" conditions -- and sometimes choosing among many available
clauses is crucial.

The solver needn't achieve completeness, but here's supporting intuition.
Once sign choices are made so that all nonzero-flagged terms have either
a sign or are completely agnostic (and have no essential sign splits),
we can wonder about a pseudo-solution:
  evaluate moments linearly in an ordered ℚ-vector space,
  e.g. lex tuples of rationals, and ask that sign and valuation
  (first nonzero index in the tuple) of evaluations of all terms
  are mutually consistent (and consistent with the log solver),
  and with the multiplicative statements of all included pairs.
If LPs don't exhibit a witness, we might hope such evaluations exist:
the level requests can serve to realize a suitable evaluation.
Terms with required sign are taken care of. For nonzero terms with
no required sign (and ignoring special equations), one could perturb on that level without violating
strict sign requests to also arrange nonzero value; this needs
the linear span test with isolate.

Practical details:
* Some terms at the end are special equations: these play no role
  bridging theories, we don't bother about their tentative value.
* Tableau built directly from sparse moment vectors; we use a
  variable that's a multiple of a moment as the coordinate for
  that moment if available.
* In partial assignments, think of not-marked-nonzero terms as
  tentatively zero.
-/

public meta section
namespace OAI.NumberTheory.RankCircuits.Tropic.X.Lex
open Lean LP

private def integerize (r : List (Nat × Rat)) : Row :=
  let n := r.foldl (fun d p => d.lcm p.2.den) 1
  r.map (fun (i,c) => (i, (↑(n / c.den) : Int)*c.num))

structure Frame where
  entries : Array Form
  full : Nat
  hot : Nat
  errors : Array (Lit × Nat)
deriving Inhabited

/-- Heuristic for sparse proofs in estimates with a number of
small errors (often at the same scale). -/
private def errors (t : Task) (es : Array Form) : Array (Lit × Nat) := Id.run do
  let idx (x : Var) := t.reprs[x.idx]!
  let mut closure := Array.replicate t.p.vars.size 0
  for x in es, i in [:es.size] do
    closure := closure.set! x.v.idx (bit i)
  for j in [:t.p.mag.size] do
    if let some (x,y,z) := prod? t.p.mag[t.p.mag.size-1-j]! then
      let cs := closure[idx z]!
      closure := closure.modify (idx x) (· ||| cs)
      closure := closure.modify (idx y) (· ||| cs)
  let mut out := #[]
  for row in t.p.mag do
    if let .cmp _ x y c := row then
      if idx x == 1 && idx y != 1 then
        out := out.push (c.flip,closure[idx y]!)
  return out
where
 prod? : MagRow → Option (Var × Var × Var)
   | .eq (.mul x y z _) => some (x,y,z)
   | .eq (.pow x y _ _) => some (x,x,y)
   | _ => none

private def coordinates (es : Array Form) : Std.HashMap Nat (Nat × Rat) × Nat := Id.run do
  let mut ids : Std.HashMap Nat (Nat × Rat) := {}
  for x in es, i in [:es.size] do
    if let .one k c := x.poly then
      if !ids.contains k then ids := ids.insert k (i,c)
  let offset := es.size - ids.size
  ids := es.foldl (fun ids x =>
    x.poly.fold (fun ids k _ =>
      if ids.contains k then ids else ids.insert k (offset + ids.size, 1)) ids) ids
  return (ids,offset + ids.size)

private def basis (es : Array Form) : LP.State := Id.run do
  let (ids,n) := coordinates es
  let mut t := LP.State.init n
  for x in es, i in [:es.size] do
    if let .one k _ := x.poly then
      if ids[k]!.1 == i then continue
    let eqn := x.poly.fold (fun ps k c =>
      let (j,b) := ids[k]!
      (j,c/b) :: ps) [(i,-1)]
    t := t.initRow i (integerize (eqn.mergeSort (fun a b => a.1 ≤ b.1)))
  return t

def init (task : Task) : Frame × LP.State := Id.run do
  let es := task.a.forms.filter fun x =>
    !task.p.passive[x.v.idx]! && task.reprs[x.v.idx]! == x.v.idx
  let hotSet := task.p.hot.fold (fun (s : Ks) i => s.insert task.reprs[i]!) {}
  let mut full := 0
  let mut hot := 0
  for x in es, i in [:es.size] do
    if x.v.idx < task.regular then full := full ||| bit i
    if hotSet.contains x.v.idx then hot := hot ||| bit i
  return (⟨es,full,hot,errors task es⟩,basis es)

structure Signs where
  nn : Nat := 0
  np : Nat := 0
  nz : Nat := 0

def signs (p : Problem) (f : Frame) : Signs := Id.run do
  let mut nn := 0
  let mut np := 0
  let mut nz := 0
  for e in f.entries, i in [:f.entries.size] do
    let v := e.v
    let b := bit i
    if p.sat.holds v.nn then nn := nn ||| b
    if p.sat.holds v.np then np := np ||| b
    if p.sat.holds v.nz then nz := nz ||| b
  return ⟨nn,np,nz &&& f.full⟩

structure Witness where
  line : Line
  target : Nat
  signed : Bool
deriving Inhabited

def claim (p : Problem) (f : Frame) (w : Witness) : Dep.Claim := Id.run do
  let c := w.line.coeff w.target
  let t := f.entries[w.target]!
  let d : Rat := c.natAbs
  let mut body := #[]
  for (i,b) in w.line.eqn do
    if i == w.target then continue
    let e := f.entries[i]!
    let v := e.v
    let m : Bool := b < 0
    let via := if p.sat.holds (v.good w.signed m) then .good
      else if !w.signed || p.sat.holds (v.weak !m) then .small else .lack
    body := body.push { x := e, c := (b : Rat) / d, via }
  return ⟨w.signed, t, c > 0, body⟩

def order (f : Frame) (v : Logs.Value) (nz : Nat) : Array Nat := Id.run do
  if nz == 0 then return #[]
  if v.ws.isEmpty then return #[nz]
  let varOf i := f.entries[i]!.v.idx
  let cmp i j := v.cmp (varOf i) (varOf j)
  let ids := (foldBits Array.push #[] nz).mergeSort (fun i j => cmp i j != .lt)
  let mut acc := #[]
  let mut mask := 0
  let mut prev := 0
  for i in ids do
    if mask != 0 && cmp prev i != .eq then
      acc := acc.push mask
      mask := 0
    prev := i
    mask := mask ||| bit i
  return acc.push mask

private def bounds (s : Signs) (groups : Array Nat) (view : Nat) : Request := Id.run do
  let mut more := 0
  let mut req := #[]
  for g in groups do
    let pin := minus view (more ||| g)
    req := req.push {
      nonneg := minus s.nn more ||| pin
      nonpos := minus s.np more ||| pin
      strict := g &&& (s.nn ||| s.np)
    }
    more := more ||| g
  return req

private def check (s : Signs) (groups : Array Nat)
    (view : Nat) (t : LP.State) : Work (Option Witness × LP.State) := do
  let req := bounds s groups view
  let (w,t) ← t.solve req
  if let some (line,b) := w then
    return (some ⟨line, low (b.strict &&& line.mask), true⟩, t)
  -- Would some requested (unsigned) nonzero be forced zero by pinning?
  if minus s.nz (s.nn ||| s.np) == 0 then return (none,t)
  let mut t := t
  let mut prev := 0
  for j in [:groups.size] do
    let k := groups.size-1-j
    let g := groups[k]!
    let b := req[k]!
    if g == b.strict then continue
    let pin := b.fixed
    t ← t.isolate pin (pin-prev)
    prev := pin
    let mut nz := minus g b.strict &&& t.basic
    while nz != 0 do
      let i := low nz
      let row := t.row i
      if minus row.mask pin == bit i then
        return (some ⟨row,i,false⟩, t)
      nz := higher nz
  return (none,t)

def solve (p : Problem) (f : Frame) (v : Logs.Value) (short : Bool)
    (t : LP.State) : Work (Option Witness × LP.State) := do
  spend (10+f.entries.size/4)
  let s := signs p f
  let groups := order f v s.nz
  let (w,t) ← check s groups 0 t
  if w.isSome then return (w,t)
  let err := f.errors.foldl (init := 0) fun m (l,k) => if p.sat.holds l then m ||| k else m
  let (w,t) ← if err == 0 then pure (none,t) else check s groups err t
  if w.isSome then return (w,t)
  if short then return (none,t)
  let (w,t) ← check s groups (err ||| f.hot) t
  if w.isSome then return (w,t)
  check s groups f.full t

end OAI.NumberTheory.RankCircuits.Tropic.X.Lex
