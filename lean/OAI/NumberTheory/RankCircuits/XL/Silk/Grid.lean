module
public import OAI.NumberTheory.RankCircuits.XL.Silk.Rules

/-!
# Silk prover: packed matrix saturation

Each node A stores a bit matrix of M(A,B,C) with rows indexed by B.
Matrix of node 1 also gives reachability. Each pass applies synchronous
rules then symmetrizes. We reconstruct proofs retroactively from the
sequence of snapshots.

-/

public section
namespace OAI.NumberTheory.RankCircuits.XL.Silk.Weave

meta section

structure Grid where
  n : Nat
  /-- n+1; one spacer bit per row. -/
  w : Nat
  mask : Nat
  lows : Nat
  highs : Nat
  full : Nat
  diag : Nat
deriving Inhabited

namespace Grid

/-- Intended n in [2,512]. -/
def make (n : Nat) : Grid :=
  let w := n + 1
  let comb (d : Nat) := ((1 <<< (d*n)) - 1) / ((1 <<< d)-1)
  let lows := comb w
  let highs := lows <<< n
  ⟨n,w,(1 <<< n)-1,lows,highs,highs-lows,comb (w+1)⟩

variable (g : Grid)

@[inline] def row (x i : Nat) : Nat :=
  x >>> (i*g.w) &&& g.mask

/-- Any nonempty bit in the row. -/
@[inline] def lowsOf (x : Nat) : Nat :=
  ((x + g.full) &&& g.highs) >>> g.n

@[inline] def flood (x : Nat) : Nat :=
  let z := (x + g.full) &&& g.highs
  z - (z >>> g.n)

/-- Gather column bits to low row by reducing modulo 2^n−1. -/
@[inline] def column (x i : Nat) : Nat :=
  let c := (x >>> i) &&& g.lows
  if c == g.lows then g.mask else c % g.mask

def liveCols (x : Nat) : Nat :=
  if x == 0 then 0 else
  let c := g.lowsOf x
  if c == g.lows then g.full else g.lows * (c % g.mask)

partial def mm (x y z : Nat) : Nat :=
  if x == 0 then z else
  let i := x.log2 % g.w
  let c := (x >>> i) &&& g.lows
  if c == 0 then z else mm (x ^^^ (c <<< i)) y (z ||| (c * g.row y i))

@[inline] def has (snap : Array Nat) (a b c : Nat) : Bool :=
  snap[a]!.testBit (b*g.w+c)

def add (snap : Array Nat) (t : Triple) : Array Nat :=
  let m := snap[t.a]! ||| (1 <<< (t.b*g.w + t.c))
  let snap := snap.set! t.a m
  let n := snap[t.b]! ||| (1 <<< (t.a*g.w + t.c))
  snap.set! t.b n

/-- Reflexivity and zero axioms, symmetrized. -/
def initial : Array Nat :=
  Array.ofFn fun i : Fin g.n =>
    if i.val == 0 then g.full
    else if i.val == 1 then g.diag ||| g.mask
    else (1 <<< (g.w+i.val)) ||| g.mask

/-- Union snapshots at specified indices. -/
partial def collect (xs : Array Nat) (s z : Nat) : Nat :=
  if s == 0 then z else
  let i := s.log2
  collect xs (s ^^^ (1 <<< i)) (z ||| xs[i]!)

partial def mirror (i x : Nat) (snap : Array Nat) : Array Nat :=
  if x == 0 then snap else
  let j := x.log2 / g.w
  let r := x >>> (j*g.w)
  let m := snap[j]! ||| (r <<< i)
  mirror i (x ^^^ (r <<< (j*g.w))) (snap.set! j m)

def active (xs : Array Nat) : Nat := Id.run do
  let mut bits := 0
  for i in [:xs.size] do
    if xs[i]! != 0 then bits := bits ||| (1 <<< i)
  return bits

/-- One synchronous pass. `cur` symmetric; rules last fired on `seen`.
Seeds are any extra premises (already included in cur) with neither input
equal to node 1; used to facilitate transitivity. -/
def step (rules : Rules) (cur seen : Array Nat) (seeds : Array Triple) :
    Array Nat := Id.run do
  let edge := cur[1]!
  let diff := cur.zipWith (· ^^^ ·) seen
  let touched := active diff
  -- Precompose: copy whole matrices backward across reachability edges.
  let mut acc := cur
  for i in [1:g.n] do
    if cur[i]! != g.full then
      let use := g.row diff[1]! i ||| (g.row edge i &&& touched)
      if use != 0 then acc := acc.set! i (collect cur use cur[i]!)
  -- Forward across reachability edges at seed outputs.
  for t in seeds do
    let z := acc[t.a]! ||| (g.row edge t.c <<< (t.b*g.w))
    acc := acc.set! t.a z
  for e in rules.join do
    let z := acc[e.k]! ||| (cur[e.d]! &&& cur[e.e]!)
    acc := acc.set! e.k z
  for e in rules.diag do
    let z := acc[e.k]! ||| (cur[e.d]! &&& g.diag) |||
      (g.flood (cur[e.k]! &&& g.diag) &&& edge)
    acc := acc.set! e.k z
  if !rules.prod.isEmpty then
    let live := diff.map g.liveCols
    for e in rules.prod do
      if diff[e.d]! != 0 || diff[e.e]! != 0 then
        let z := acc[e.k]!
        let keep := g.flood (g.full ^^^ z)
        if keep != 0 then
          let x := keep &&& (diff[e.d]! ||| (cur[e.d]! &&& live[e.e]!))
          let z := g.mm x cur[e.e]! z
          let z := if e.d == e.e then z else
            let x := keep &&& (diff[e.e]! ||| (cur[e.e]! &&& live[e.d]!))
            g.mm x cur[e.d]! z
          acc := acc.set! e.k z
  for e in rules.meet do
    let row := g.row edge e.k
    let changed := g.row diff[1]! e.k != 0
    for i in [1:g.n] do
      if changed || diff[i]! != 0 then
        let x := cur[i]!
        let c := g.lows &&& (x >>> e.d) &&& (x >>> e.e)
        let z := acc[i]! ||| (c <<< e.k) ||| ((g.lows &&& (x >>> e.k)) * row)
        acc := acc.set! i z
  for e in rules.div do
    let row := g.row edge e.k
    let changed := diff[e.d]! != 0 || g.row diff[1]! e.k != 0
    for i in [1:g.n] do
      if changed || diff[i]! != 0 then
        let x := cur[i]!
        let c := g.column x e.e
        let out := g.lowsOf (cur[e.d]! &&& (g.lows * c))
        let z := acc[i]! ||| (out <<< e.k) ||| ((g.lows &&& (x >>> e.k)) * row)
        acc := acc.set! i z
  if acc == cur then return cur
  let out := acc
  for i in [1:g.n] do
    let x := out[i]! ^^^ cur[i]!
    if x != 0 then acc := g.mirror (i*g.w) x acc
  return acc

end Grid
end
end OAI.NumberTheory.RankCircuits.XL.Silk.Weave
