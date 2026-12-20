module

public import OAI.NumberTheory.RankCircuits.XL.EC.Kron

/-!
# Small Nullstellensatz certificate search

A variant of Buchberger with separate inverse variables and nonzero targets.
Uses standard Gröbner ideas including product/chain criteria, sugar-style
ordering, packed monomials, and back-propagation through proof traces.
Heuristic; no correctness required (certificates checked separately).
-/

public meta section
namespace OAI.NumberTheory.RankCircuits.XL.EC

namespace Wind.GB

abbrev M := StateT Nat (Except String)

def spend (n : Nat) : M Unit := do
  let r ← get
  if n > r then throw "GB cost limit"
  set (r-n)

-- Pack grevlex monomials in radix 2^14:
--     degree * slot - little-endian powers.
def vars : Nat := 32
def bits : Nat := 14
def pos (i : Nat) := bits*i
def slot := 1 <<< pos vars
def mask := (1 <<< bits) - 1
def degLimit := 4095
def hi := ((slot - 1) / mask) <<< (bits-1)
def top := slot <<< bits

def deg (m : Nat) := (m + (slot-1)) >>> pos vars
def exp (m i : Nat) := ((top-m) >>> pos i) &&& mask
def variableKey (i : Nat) := slot - (1 <<< pos i)

-- m divides n iff n's powers dominate m's. A negative digit
-- shows up in high bits.
def divides (m n : Nat) : Bool :=
  (((m + top) - n) &&& hi) == 0

def lcm (m n : Nat) : Nat :=
  -- t has digit 2^(bits-1) + n_i - m_i
  let t := m + (top + hi) - n
  let b := t &&& hi
  -- select positive parts n_i - m_i
  let a := t &&& (b - (b >>> (bits-1)))
  -- sum digits via modulo
  m + (((a % mask) <<< pos vars) - a)

structure T where
  m : Nat
  c : Rat
deriving Inhabited, Repr

def one : T := ⟨0,1⟩
abbrev P := List T

def nat (k : Nat) : P := if k == 0 then [] else [⟨0,k⟩]
def atom (i : Nat) : P := [⟨variableKey i, 1⟩]
def neg (p : P) : P := p.map fun t => ⟨t.m, -t.c⟩

-- Coefficient guard.
def cap := 1 <<< 8192

def check (c : Rat) : M Unit := do
  if cap ≤ c.num.natAbs || cap ≤ c.den then throw "GB coefficient limit"

partial def merge (a b acc : P) : M P := do
  match a,b with
  | [],_ => return List.reverseAux acc b
  | _,[] => return List.reverseAux acc a
  | x::xs,y::ys =>
    if x.m == y.m then
      let c := x.c+y.c
      check c
      merge xs ys (if c == 0 then acc else ⟨x.m,c⟩ :: acc)
    else if x.m > y.m then merge xs b (x::acc)
    else merge a ys (y::acc)

def add (a b : P) : M P := do
  spend (a.length + b.length)
  merge a b []

-- t nonzero.
def scale (p : P) (t : T) : M P := do
  spend p.length
  let mut out := []
  for x in p do
    let y := T.mk (x.m+t.m) (x.c*t.c)
    if deg y.m > degLimit then throw "GB degree limit"
    check y.c
    out := y :: out
  return out.reverse

partial def multiplyAux (p : P) (ys : Array T) (i n : Nat) : M P := do
  if n < 1 then return []
  if n == 1 then scale p ys[i]!
  else
    let k := n / 2
    add (← multiplyAux p ys i k) (← multiplyAux p ys (i+k) (n-k))

def mul (p q : P) : M P :=
  if p.length ≥ q.length then multiplyAux p q.toArray 0 q.length
  else multiplyAux q p.toArray 0 p.length

partial def pow (p : P) (n : Nat) : M P := do
  if n == 0 then return [one]
  if n == 1 then return p
  let q ← pow p (n/2)
  let q ← mul q q
  if n%2 == 0 then return q else mul q p

-- Proof is a list of prior rule multiples, plus possibly a single input equation.
structure Row where
  p : P
  sugar : Nat
  source : Option Nat := none
  steps : List (Nat × T) := []
deriving Inhabited

structure Rule extends Row where
  hd : T
  inv : Rat
  defect : Nat
deriving Inhabited

def insertRule (r : Row) (t : T) : Rule := ⟨r,t,t.c⁻¹, r.sugar - deg t.m⟩

structure Base where
  rules : Array Rule := #[]
  order : List Nat := []

def Base.insert (B : Base) (r : Rule) : Base :=
  let i := B.rules.size
  -- in increasing defect, ties prefer earlier
  let k := B.order.findIdx (fun j => r.defect < B.rules[j]!.defect)
  ⟨B.rules.push r, B.order.take k ++ i :: B.order.drop k⟩

partial def reduce (B : Base) (headOnly : Bool) (r : Row) (acc : P := []) : M Row := do
  let x :: xs := r.p | return { r with p := acc.reverse }
  spend (B.rules.size/4+1)
  let hit := B.order.find? (fun j => divides B.rules[j]!.hd.m x.m)
  let hit := hit.filter (fun j => acc.isEmpty || B.rules[j]!.defect + deg x.m ≤ r.sugar)
  if let some j := hit then
    let y := B.rules[j]!
    let t := T.mk (x.m-y.hd.m) (-(x.c*y.inv))
    check t.c
    let p ← add xs (← scale y.p.tail t)
    reduce B headOnly {
      r with p
             steps := (j,t)::r.steps
             sugar := max r.sugar (y.defect + deg x.m)
    } acc
  else if headOnly then return r
  else reduce B headOnly { r with p := xs } (x::acc)

-- Tasks
inductive Kind
| source (i : Nat)
| pair (older newer : Nat)

structure Task where
  kind : Kind
  rank : Nat
  lcm : Nat

def Task.le (x y : Task) := if x.rank == y.rank then decide (x.lcm ≤ y.lcm) else decide (x.rank ≤ y.rank)

def pairTasks (B : Base) (x : Rule) : M (List Task) := do
  spend (2*B.rules.size)
  let mut pool := []
  for j in B.order do
    let m := B.rules[j]!.hd.m
    let l := lcm m x.hd.m
    pool := (l,j,l == m + x.hd.m) :: pool
  -- stable sort by lcm, ties prefer coprime
  pool := pool.reverse.mergeSort fun (l,_,free) (k,_,free') =>
    if l == k then free || !free' else decide (l < k)
  let mut minimal := []
  let mut out := []
  for (l,j,free) in pool do
    spend (minimal.length/4)
    unless minimal.any (divides · l) do
      minimal := l::minimal
      unless free do
        let defect := max x.defect B.rules[j]!.defect
        out := { kind := .pair j B.rules.size, rank := 2*deg l + defect, lcm := l } :: out
  return out.mergeSort Task.le

def prepare (B : Base) (sources : Array Row) (t : Task) : M (Option Row) := do
  spend (1+B.rules.size/2)
  match t.kind with
  | .source i => return some sources[i]!
  | .pair i j =>
    let a := B.rules[i]!
    let b := B.rules[j]!
    let l := t.lcm
    for k in [j+1:B.rules.size] do
      let m := B.rules[k]!.hd.m
      if divides m l && lcm m a.hd.m < l && lcm m b.hd.m < l then return none
    if deg l > degLimit then throw "GB degree limit"
    let u := T.mk (l-a.hd.m) a.inv
    let v := T.mk (l-b.hd.m) (-b.inv)
    let p ← add (← scale a.p.tail u) (← scale b.p.tail v)
    return some {
      p
      sugar := deg l + max a.defect b.defect
      steps := [(i,u),(j,v)]
    }

structure Found where
  base : Base
  index : Nat
  hit : Row

partial def search (B : Base) (sources : Array Row) (targets : Array Row) (todo : List Task) :
    M Found := do
  let t :: todo := todo | throw "GB exhausted (not obviously inconsistent)"
  match ← prepare B sources t with
  | none => search B sources targets todo
  | some r =>
    let r ← reduce B false r
    match r.p with
    | [] => search B sources targets todo
    | h::_ =>
      let x := insertRule r h
      let B' := B.insert x
      -- Check whether any target now reduces to zero.
      let mut next := #[]
      let mut win := none
      for g in targets do
        let g ← if divides h.m g.p.head!.m then reduce B' true g else pure g
        if g.p.isEmpty then
          win := some (Found.mk B' next.size g)
          break
        next := next.push g
      match win with
      | some w => return w
      | none =>
        spend (todo.length/4)
        search B' sources next (todo.merge (← pairTasks B x) Task.le)

partial def sumAux (ps : Array P) (i n : Nat) : M P := do
  if n == 0 then return []
  if n == 1 then return ps[i]!
  let k := n / 2
  add (← sumAux ps i k) (← sumAux ps (i+k) (n-k))

def collect (ps : List P) := sumAux ps.toArray 0 ps.length

def back (r : Row) (c : P) (a : Array (List P)) : M (Array (List P)) := do
  if c.isEmpty then return a
  let mut b := a
  for (j,t) in r.steps do
    let f ← scale c t
    b := b.modify j (f :: ·)
  return b

def traceHit (count : Nat) (w : Found) : M (Array P) := do
  let mut out := Array.replicate count []
  let n := w.base.rules.size
  let mut a ← back w.hit [one] (Array.replicate n [])
  for i in [:n] do
    let j := n-i-1
    let r := w.base.rules[j]!
    let c ← collect a[j]!
    if let some k := r.source then
      out := out.set! k c
    a ← back r.toRow c (a.set! j [])
  return out

/--
Inputs f equalities, h nonzeros. Output j, c such that

`h[j] + ∑ c[i] * f[i] = 0`

as polynomial identity upon replacing extra variables from `n` on by `1/h[i]`.
-/
def solve (n : Nat) (f h : Array P) : M (Nat × Array P) := do
  if n+h.size > vars then throw "too many GB variables"
  if let some j := h.findIdx? List.isEmpty then
    return (j, Array.replicate f.size [])
  let mut sources := #[]
  for i in [:f.size] do
    if let some t := f[i]!.head? then
      sources := sources.push { p := f[i]!, sugar := deg t.m, source := some i }
  for i in [:h.size] do
    if h[i]!.head!.m != 0 then
      let p ← add (← mul h[i]! (atom (n+i))) (neg [one])
      sources := sources.push { p, sugar := deg p.head!.m + 3 }
  let targets := h.map fun p => { p, sugar := deg p.head!.m }
  let todo := (List.range sources.size).map fun i =>
    let l := sources[i]!.p.head!.m
    { kind := .source i, rank := deg l + sources[i]!.sugar, lcm := l }
  let w ← search {} sources targets (todo.mergeSort Task.le)
  return (w.index, ← traceHit f.size w)
