module

public meta import OAI.NumberTheory.RankCircuits.XTrop.Ranks

/-!
Log LP: as in trop, find lexicographic weights for terms, subject
to multiplicative identities and magnitude comparisons, or certify
impossibility. Here LP levels tied to an ordering of all scales;
extract learned constraints (cuts) on their relative orders,
any of which can often be reused. All levels in one lexicographic LP.
-/

public meta section
namespace OAI.NumberTheory.RankCircuits.Tropic.X.Logs
open Lean LP Ranks

/-!
Equality row with condition true: need signed slack = 0.
`cmp g x y` means x ≼ₐ[g] y.
Slack on row = log y - log x.
Weak row with premise (cmp, x nz) means need slack nonnegative modulo scale g.
Strict row with premise (not cmp, y nz) means need slack negative modulo g.
Cost row for g gives log size of max(2,g).
-/

structure Types where
  weak : Nat := 0
  strict : Nat := 0
  cost : Nat := 0
deriving Inhabited

def Types.union (a b : Types) : Types :=
  ⟨a.weak ||| b.weak, a.strict ||| b.strict, a.cost ||| b.cost⟩

structure Modes where
  eq : Nat := 0
  byScale : Array Types

def Modes.union (m : Modes) : Types :=
  m.byScale.foldl Types.union {}

private def modes (p : Problem) : Modes := Id.run do
  let mut eq := 0
  let mut byScale := Array.replicate p.numScales ({} : Types)
  for row in p.mag, i in [:p.mag.size] do
    let b := bit (p.vars.size+i)
    match row with
    | .eq r => if r.prem?.all p.sat.holds then eq := eq ||| b
    | .cost g _ => byScale := byScale.modify g.idx fun t => {t with cost := t.cost ||| b}

    | .cmp g x y c =>
      if p.sat.holds c && p.sat.holds x.nz then
        byScale := byScale.modify g.idx fun t => {t with weak := t.weak ||| b}
      else if p.sat.holds c.flip && p.sat.holds y.nz then
        byScale := byScale.modify g.idx fun t => {t with strict := t.strict ||| b}
  return ⟨eq,byScale⟩

/-- Bound requests at each level.

A scale g has zero log weight until just after its assigned layer,
then is required positive (unless it is a last-layer scale).
Orders among last-layer scales won't need to be separated.

Thus for a weak row at g, impose nonnegativity on levels through g's layer.
For a strict row at g, similarly; and negativity required at g's layer.
A blocked LP gives a new cut on orders. Indeed a witness at level i
sums positively using a strict request there ("target"), but the vectors
sum to zero. By the valuation bounds this forces the scale of the target
to be bounded by the maximum of scales of weak pieces needed to sum to
zero. Precisely, the dependencies are:
* cost with negative coefficient (we needed upper bound zero); and
* weak-comparison pieces.
These are all from layer i or later. We include scale 0 implicitly.

The new bound invalidates the current schedule. For a cost target, which
is from the layer just before i, we learn a weak bound. For a strict-comp
target it's strengthened to strict bound.

(N.B.: Earlier layers mean *larger* scales.)
-/
private def layers (m : Modes) (all : Types) (ls : Layers) : Array Bounds := Id.run do
  let atLeast := ls.map (fun rem =>
    foldBits (fun t i => Types.union t m.byScale[i]!) {} rem)
  return atLeast.mapIdx fun i t => {
    nonneg := m.eq ||| t.weak ||| all.cost
    nonpos := m.eq ||| t.cost ||| all.strict
    strict := (if i == 0 then 0 else minus atLeast[i-1]!.cost t.cost) |||
      minus t.strict (atLeast[i+1]?.getD {}).strict }

private def newCut (p : Problem) (w : Line) (b : Bounds) : Cut := Id.run do
  let mut target : Option Cuts.Piece := none
  let mut rest := #[]
  for (i,c) in w.eqn do
    let piece : Cuts.Piece := ⟨p.mag[i-p.vars.size]!, c < 0⟩
    if target.isNone && b.strict.testBit i then
      target := some piece
      if c.natAbs > 1 then rest := rest.push (piece,c.natAbs-1)
    else rest := rest.push (piece,c.natAbs)
  let t := target.get!
  match t.row with
  | .cost g .. | .cmp g .. => return cut ⟨g,t,rest⟩
  | _ => return unreachable!

structure State where
  cuts : Array Cut := #[]
  table : LP.State
  solves : Nat := 0
deriving Inhabited

private def up (p : Problem) (t : LP.State) : LP.State := Id.run do
  let mut t := t
  for i in [t.size-p.vars.size:p.mag.size] do
    t := t.extend (Row.tidy p.mag[i]!.vec)
  return t

private def scan (p : Problem) (bounds : Request) (s : State) :
    Work (Option Cut × State) := do
  let (w,table) ← (up p s.table).solve bounds
  return (w.map (fun (l,b) => newCut p l b), ⟨s.cuts,table,s.solves+1⟩)

/-- Weight vector with one denominator and sparse numerator. -/
structure Weight where
  d : Int
  cs : List (Nat × Int)
deriving Inhabited, Repr

private def fromTable (t : LP.State) (offsets : Nat) (i : Nat) : Weight := Id.run do
  -- Variable i itself is free, so value is -eval / coeff.
  let r := t.row i
  if r.mask &&& offsets == 0 then return ⟨1,[]⟩
  let d := -(r.coeff i)
  let mut cs := []
  for b in t.b, k in [:t.b.size] do
    let a := r.eval b
    if a != 0 then cs := (k, if d < 0 then -a else a) :: cs
  return ⟨if d < 0 then -d else d,cs.reverse⟩

def Weight.cmp (x y : Weight) : Ordering :=
  go x.d y.d x.cs y.cs
where
 go (d e : Int) : List (Nat × Int) → List (Nat × Int) → Ordering
  | [], [] => .eq
  | [], (_,b)::_ => compare 0 b
  | (_,a)::_, [] => compare a 0
  | (i,a)::xs, (j,b)::ys =>
    if i < j then compare a 0
    else if j < i then compare 0 b
    else
      match compare (a*e) (b*d) with
      | .eq => go d e xs ys
      | c => c

structure Value where
  ws : Array Weight := #[]
deriving Inhabited

def Value.cmp (v : Value) (i j : Nat) : Ordering :=
  if v.ws.isEmpty then .eq else v.ws[i]!.cmp v.ws[j]!

private def result (p : Problem) (s : State) : Value :=
  let offsets := s.table.b.foldl (fun m b => m ||| b.strict) 0
  ⟨Array.ofFn fun i : Fin p.vars.size => fromTable s.table offsets i⟩

private partial def loop (p : Problem) (m : Modes) (all : Types)
    (active : Array Cut) (s : State) :
    Work (Except Cdcl.Clause Value × State) := do
  Core.checkSystem "xtrop ranks"
  spend (10+active.size)
  match Ranks.solve p.numScales active with
  | .error c => return (.error (Cuts.makeClause p c),s)
  | .ok ls =>
    let (w,s) ← scan p (layers m all ls) s
    if let some cut := w then
      loop p m all (active.push cut) {s with cuts := s.cuts.push cut}
    else return (.ok (result p s),s)

def solve (p : Problem) (s : State) : Work (Except Cdcl.Clause Value × State) := do
  let m := modes p
  spend (p.mag.size/4)
  let all := m.union
  if all.strict == 0 then return (.ok {},s)
  loop p m all (s.cuts.filter (fun c => c.prem.all p.sat.holds)) s

end OAI.NumberTheory.RankCircuits.Tropic.X.Logs
