module

public meta import Lean

/-!
# Incremental sparse linear feasibility

A small dual-simplex engine for `scl`. We work homogeneously; for a finite
system with some strict inequalities, feasibility is equivalent by scaling
to feasibility replacing open zero bounds by one.
Row coefficients and infeasibility certificates are integers. The procedure
is an untrusted oracle; its certificates are turned into Lean proofs
separately.

## API

Open `OAI.NumberTheory.Transcendence.Arith.Scl`. The variables are `x[0]`, ..., `x[n-1]`,
ranging freely over the rationals or reals.

* Make a tableau `let t := Simplex.init n`.
* Assert constraints with `t := t.push rel form`. This doesn't yet check
  feasibility. `form` is a list of pairs `(variable index, coefficient)`,
  denoting a sum of terms. Variable indices must be less than `n`. A
  constraint is oriented `0 ≤ form` for `rel = .le` (similarly `.lt`, `.eq`).
* Use `t.repair pivotBudget`. If feasible, expect `some (.ok t')`,
  an updated tableau on the same system; can continue incrementally.
  If infeasible, expect `some (.error cert)`, a sparse certificate.
  `cert` is a list of pairs `(n + constraint index, coefficient)`.
  Constraint indices are 0-based, in order of assertion. Coefficients
  nonzero, positive except possibly for equations. The corresponding
  combination of constraints should be `0 < 0`. (Of course the user
  must produce the actual Lean proof in a separate step.)
  `none` means pivot budget would be exceeded.

## Implementation

Call the linear form of a constraint its slack variable. Each original
or slack variable has a nominal value (zero in general, one for strict
slacks). `Table.nonbasic` gives the nonbasic variables: the original
variables are linear forms on these (hence so are the slacks).
The current assignment sets the nonbasic variables to their nominal
values.

Repair picks the first violated constraint, computes its row on
nonbasic variables, and looks for a nonbasic variable which could
move in a feasible direction to restore this constraint. If there is
none we have a conflict: multiplying out the row gives our certificate.
Otherwise pivot, ignoring possible violation of other constraints
(which will be caught in subsequent iterations if still violated). The
sparse implementation has explicit rows only for the originals, and
keeps a conservative bitset of possibly violated constraints.

Intended for sparse, short forms in hundreds or maybe a few thousands
of variables; there's recursive code along lists of terms.
-/

public meta section
namespace OAI.NumberTheory.Transcendence.Arith.Scl

/-- Kind of a relation (oriented from left to right). -/
inductive Rel
  | le | lt | eq
  deriving Inhabited, BEq, Repr, Hashable

namespace Simplex

/-- Integer linear form on variables indexed by naturals.
Internally we use a strictly increasing list (coefficients nonzero);
on input this is not required. -/
abbrev Form := List (Nat × Int)

private def rawScale (k : Int) : Form → Form
  | [] => []
  | (x, c)::ps => (x, k*c) :: rawScale k ps

def scale (k : Int) (a : Form) : Form :=
  if k == 1 then a else if k == 0 then [] else rawScale k a

@[inline] private def sc (k : Int) (p : Nat × Int) :=
  if k == 1 then p else (p.1, k*p.2)

/-- Sparse linear combination with nonzero multipliers. -/
partial def combine (m n : Int) (a b : Form) : Form :=
  match a, b with
  | [], _ => scale n b
  | _, [] => scale m a
  | p::a', q::b' =>
    if p.1 < q.1 then sc m p :: combine m n a' b
    else if q.1 < p.1 then sc n q :: combine m n a b'
    else
      let c := m*p.2 + n*q.2
      if c == 0 then combine m n a' b' else (p.1, c) :: combine m n a' b'

def coeff (j : Nat) : Form → Int
  | [] => 0
  | (x, c)::ps => if x == j then c else if x < j then coeff j ps else 0

/-- Row `d x = value + form`. Form variables stand for displacement
from their nominal values. Thus `value / d` is the present value.
We allow the trivial row for nonbasic variables. -/
structure Row where
  d : Nat := 1
  value : Int := 0
  form : Form := []
  deriving Inhabited, Repr

private def content (g : Nat) : Form → Nat
  | [] => g
  | p::ps => if g == 1 then 1 else content (Nat.gcd g p.2.natAbs) ps

private def rawDiv (g : Int) : Form → Form
  | [] => []
  | (x, c)::ps => (x, Int.tdiv c g) :: rawDiv g ps

def row (d : Nat) (value : Int) (form : Form) : Row :=
  let g := if d == 1 then 1 else content d form
  if g == 1 then ⟨d, value, form⟩
  else ⟨d/g, Int.tdiv value g, rawDiv g form⟩

/-- `(m*a.num + n*b.num)/(m*a.den)`, with positive m. -/
def Row.mix (a b : Row) (m : Nat) (n : Int) : Row :=
  if n == 0 then a else
  let g := if m == 1 then 1 else Nat.gcd m n.natAbs
  let m := if g == 1 then m else m/g
  let n := if g == 1 then n else n.tdiv g
  row (m*a.d) (m*a.value + n*b.value) (combine m n a.form b.form)

@[inline] def Row.fma (a : Row) (k : Int) (b : Row) : Row :=
  Row.mix a b b.d (k*a.d)

structure Con where
  tag : Rel
  form : Form
  deriving Inhabited, Repr

/-- Homogeneous tableau. Original (free) variables have indices in `[0, n)`;
each asserted constraint introduces a slack variable starting at `n`.
Explicit row only for each original variable; expresses it in terms
of nonbasic variables (free variables or tight slacks).
-/
structure Table where
  rows : Array Row
  /-- Constraints indexed by slack index (padding for originals). -/
  cons : Array Con
  /-- For each nonbasic, bitset of dependent row indices (conservative). -/
  occurs : Array Nat
  /-- For each original variable, bitset of incident constraints. -/
  incident : Array Nat
  /-- Free originals and tight constraints. -/
  nonbasic : Nat
  /-- Constraints that may be violated. -/
  todo : Nat := 0
  pivots : Nat := 0
  deriving Inhabited, Repr

def init (n : Nat) : Table where
  rows := (Array.range n).map fun x => ⟨1, 0, [(x, 1)]⟩
  cons := Array.replicate n default
  occurs := (Array.range n).map (fun i => 1 <<< i)
  incident := Array.replicate n 0
  nonbasic := (1 <<< n) - 1

namespace Table

@[inline] def n (t : Table) := t.rows.size
@[inline] def size (t : Table) := t.cons.size

def reduce (rows : Array Row) : Form → Row
  | [] => {}
  | [(x, 1)] => rows[x]!
  | (x, k)::ps => (reduce rows ps).fma k rows[x]!

/-- Sign of `form - (if one then 1 else 0)`, up to positive scale. -/
def eval (rows : Array Row) (one : Bool) (f : Form) : Int :=
  loop f (if one then -1 else 0) 1
where
  loop (ps : Form) (v : Int) (d : Nat) : Int :=
    match ps with
    | [] => v
    | (x, k)::qs =>
      let r := rows[x]!
      loop qs (r.d*v + k*d*r.value) (r.d*d)

@[inline] def ok (v : Int) (strict : Bool) : Bool :=
  if strict then v > 0 else v ≥ 0

@[inline] def holds (t : Table) (f : Form) (strict : Bool) : Bool :=
  ok (eval t.rows false f) strict

/-- Queue a constraint `0 R f`. -/
def push (t : Table) (tag : Rel) (f : Form) : Table :=
  let bit := 1 <<< t.size
  { t with
    cons := t.cons.push ⟨tag, f⟩
    occurs := t.occurs.push 0
    incident := f.foldl (fun a p => a.modify p.1 (· ||| bit)) t.incident
    todo := t.todo ||| bit }

/-- Pivot: `i` leaves the basis, `j` enters. `k` is coefficient of
`j` in row `r` for `i`. -/
partial def pivot (t : Table) (i : Nat) (r : Row) (j : Nat) (k : Int) : Table :=
  let v := if t.cons[i]!.tag == .lt then r.value-r.d else r.value

  -- delta is a row for zero with coeff j = k
  let delta : Row := ⟨1, v, combine 1 1 r.form [(i, -Int.ofNat r.d)]⟩
  let (rows, todo, s) := go delta t.incident t.rows t.todo 0 t.occurs[j]!
  let occurs := delta.form.foldl (fun a p => a.modify p.1 (· ||| s)) t.occurs
  let nonbasic := t.nonbasic ^^^ (1 <<< i) ^^^ (1 <<< j)
  { t with rows, nonbasic, todo := todo ^^^ (todo &&& nonbasic),
           occurs := occurs.set! j 0, pivots := t.pivots + 1 }
where
  go (delta : Row) (incident : Array Nat) (rows : Array Row)
      (todo s scan : Nat) : Array Row × Nat × Nat :=
    if scan == 0 then (rows, todo, s)
    else
      let x := scan.log2
      let bit := 1 <<< x
      let old := rows[x]!
      let c := coeff j old.form
      if c == 0 then go delta incident rows todo s (scan ^^^ bit) else
      let new := Row.mix old delta k.natAbs (if k < 0 then c else -c)
      go delta incident (rows.set! x new) (todo ||| incident[x]!) (s ||| bit) (scan ^^^ bit)

/-- A contradiction certificate is an integer combination of slacks
summing to zero and including at least one strictly positive term.
Index by variable (slack) index, not constraint index. -/
abbrev Cert := Form

def choose (t : Table) (f : Form) (low : Bool) : Option (Nat × Int) :=
  f.find? fun (j, k) =>
    j < t.n || (low == decide (k > 0) && t.cons[j]!.tag != .eq)

/-- First known violation and remaining todo mask. -/
partial def first? (rows : Array Row) (cons : Array Con) (todo : Nat) :
    Option (Nat × Bool × Nat) :=
  if todo == 0 then none else
    let i := (todo ^^^ (todo-1)).log2
    let rest := todo &&& (todo-1)
    let c := cons[i]!
    let v := eval rows (c.tag == .lt) c.form
    if v < 0 then some (i, true, rest)
    else if v != 0 && c.tag == .eq then some (i, false, rest)
    else first? rows cons rest

inductive Result where
  | ok (t : Table)
  | conflict (cert : Cert) (pivots : Nat)
  | exhausted (t : Table)
  deriving Inhabited

partial def repairCore (t : Table) (budget : Nat) : Result :=
  match first? t.rows t.cons t.todo with
  | none => .ok {t with todo := 0}
  | some (i, low, rest) =>
    let r := reduce t.rows t.cons[i]!.form
    match t.choose r.form low with
    | none =>
      let d := Int.ofNat r.d
      .conflict (if low then (i, d) :: scale (-1) r.form else (i, -d)::r.form) t.pivots
    | some (j, k) =>
      if budget == 0 then .exhausted t else
      repairCore (pivot {t with todo := rest} i r j k) (budget-1)

/-- Restore feasibility with Bland-style pivot priorities.
`none` means pivot budget exhausted. -/
def repair (t : Table) (budget : Nat) : Option (Except Cert Table) :=
  match repairCore t budget with
  | .ok t => some (.ok t)
  | .conflict c _ => some (.error c)
  | .exhausted _ => none

/-- Try proving `0 ≤ f` (strict if indicated) using limited simplex.
Assumes feasible. If successful returns certificate for the system
augmented by the negation of this assertion. -/
def prove (t : Table) (f : Form) (strict : Bool) (budget : Nat) : Option Cert :=
  if !t.holds f strict then none
  else if budget == 0 then
    let r := reduce t.rows f
    if (t.choose r.form false).isNone then some ((t.size, Int.ofNat r.d)::r.form)
    else none
  else
    let t := t.push (if strict then .le else .lt) (scale (-1) f)
    match t.repair budget with
    | some (.error cert) => some cert
    | _ => none

end Table
end Simplex
end OAI.NumberTheory.Transcendence.Arith.Scl
