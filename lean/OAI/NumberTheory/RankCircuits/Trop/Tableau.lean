module

public meta import Lean.Meta.Basic

/-!
A small incremental sparse LP solver.

Homogeneous equations, initially one basic variable (slack) per row.
Bounds through or strengthening zero. Dual-simplex-like repair using
least-index pivots. Integer sparse tableau rows serve as certificates;
when the violated equation cannot pivot, all its nonzero terms are forced
to have the same sign (or be zero) by bounds.
-/

public meta section

namespace OAI.NumberTheory.RankCircuits.Tropic

open Lean

abbrev Row := List (Nat × Int)

namespace Row

def negate (r : Row) : Row := r.map fun (i,c) => (i,-c)

def coeff (j : Nat) : Row → Int
  | [] => 0
  | (i,c)::r =>
    if i < j then coeff j r
    else if i == j then c else 0

-- For very short input rows.
private def insert (i : Nat) (c : Int) : Row → Row
  | [] => [(i,c)]
  | (j,d)::r =>
    if i < j then (i,c)::(j,d)::r
    else if i == j then
      let v := c+d
      if v == 0 then r else (i,v)::r
    else (j,d)::insert i c r

def tidy (r : Row) : Row :=
  r.foldr (fun (i,c) s => if c == 0 then s else insert i c s) []

private partial def combine (a b : Int) (r s acc : Row) : Row :=
  match r, s with
  | _, [] => tail a r acc
  | [], _ => tail b s acc
  | (i,c)::r', (j,d)::s' =>
    if i < j then combine a b r' s ((i,a*c)::acc)
    else if j < i then combine a b r s' ((j,b*d)::acc)
    else
      let v := a*c+b*d
      combine a b r' s' (if v == 0 then acc else (i,v)::acc)
where
  tail (k : Int) (r acc : Row) :=
    let t := if k == 1 then r else r.map fun (i,c) => (i,k*c)
    acc.foldl (fun l p => p::l) t

private def gcd (g : Nat) : Row → Nat
  | [] => g
  | (_,c)::r => if g == 1 then 1 else gcd (Nat.gcd g c.natAbs) r

def elim (r : Row) (c : Int) (s : Row) (d : Int) : Row :=
  let t := if d < 0 then combine (-d) c r s [] else combine d (-c) r s []
  let g := gcd 0 t
  if g < 2 then t else t.map fun (i,v) => (i,v.tdiv g)

end Row

inductive Box where
  | free | fixed
  | side (minus strict : Bool)
deriving Inhabited, Repr

namespace Box

def canMove (minus : Bool) : Box → Bool
  | .free => true
  | .fixed => false
  | .side m _ => m == minus

def tight : Box → Bool
  | .side _ s => s
  | _ => false

def pinned : Box → Bool
  | .fixed => true
  | _ => false

def origin : Box → Int
  | .side m true => if m then -1 else 1
  | _ => 0

end Box

structure Table where
  /-- basic → row; nonbasic → empty. -/
  rows : Array Row
deriving Inhabited

namespace Table

def init (n : Nat) : Table := ⟨Array.replicate n []⟩

def get (t : Table) (i : Nat) : Row := t.rows[i]!

def push (t : Table) (raw : Row) : Table :=
  let initial := Row.tidy raw
  let row := initial.foldl (init := initial ++ [(t.rows.size,1)]) fun row (j,_) =>
    let s := t.get j
    if s.isEmpty then row
    else Row.elim row (Row.coeff j row) s (Row.coeff j s)
  ⟨t.rows.push row⟩

def pivot (t : Table) (i j : Nat) (d : Int) : Table :=
  let s := t.get i
  let rows := (t.rows.set! i []).map fun r =>
    let c := Row.coeff j r
    if c == 0 then r else Row.elim r c s d
  ⟨rows.set! j s⟩

private def eval (b : Array Box) (acc : Int) : Row → Int
  | [] => acc
  | (i,c)::r =>
      let acc := match b[i]! with
        | .side m true => if m then acc-c else acc+c
        | _ => acc
      eval b acc r

def value (t : Table) (b : Array Box) (i : Nat) : Rat :=
  let z := b[i]!.origin
  let r := t.get i
  if r.isEmpty then z
  else (z : Rat) - (eval b 0 r : Rat)/(Row.coeff i r : Rat)

private inductive Action where
  | pivot (i j : Nat) (d : Int)
  | clash (cert : Row)
  | done

private def step (t : Table) (b : Array Box) : Action := Id.run do
  for i in [:t.rows.size] do
    if let .free := b[i]! then continue
    let r := t.get i
    if r.isEmpty then continue
    let v := eval b 0 r
    if v == 0 then continue
    let neg : Bool := v < 0
    if b[i]!.canMove (neg == (Row.coeff i r < 0)) then continue
    for (j,c) in r do
      if b[j]!.canMove (neg == (c < 0)) then
        return .pivot i j c
    return .clash (if neg then r.negate else r)
  return .done

/-- Feasibility under bounds; conflict row if infeasible. -/
partial def solve (t : Table) (b : Array Box) : CoreM (Option Row × Table) := do
  match t.step b with
  | .done => return (none,t)
  | .clash r => return (some r,t)
  | .pivot i j d =>
    Lean.Core.checkSystem "trop"
    solve (t.pivot i j d) b

/-- Exchange pinned basics with unpinned variables wherever possible. -/
def isolate (init : Table) (b : Array Box) : Table := Id.run do
  let mut t := init
  for i in [:b.size] do
    if b[i]!.pinned then
      if let some (j,c) := (t.get i).find? (fun p => !b[p.1]!.pinned) then
        t := t.pivot i j c
  return t

end Table
end OAI.NumberTheory.RankCircuits.Tropic
