module

/-!
Fast bit-vertical packing/unpacking for certificate generation.

Let q be width rounded to a power of two.
We work with q planes, each a Nat containing ceil(n/q) blocks of q bits.
A transpose exchanging the plane dimension and intra-block dimension
gives horizontal storage of each row in contiguous bits (though row
order is permuted); then use ordinary scalar codecs.
-/

namespace OAI.Tactic.SIMD

namespace Transpose

def mask (b : Nat) := (1 <<< b) - 1

/-- Split q planes of n bits. -/
def split (n : Nat) : (depth : Nat) → Nat → Array Nat → Array Nat
  | 0, x, acc => acc.push x
  | k+1, x, acc =>
    let b := n <<< k
    let acc := split n k (x &&& mask b) acc
    split n k (x >>> b) acc

def join (n : Nat) (a : Array Nat) : (depth start : Nat) → Nat
  | 0, i => a[i]!
  | k+1, i =>
    join n a k i ||| (join n a k (i + (1 <<< k)) <<< (n <<< k))

def wave (n d : Nat) : Nat := Id.run do
  let mut x := mask d
  let mut b := 2*d
  for _ in [:n.log2 + 1] do
    if b ≥ n then break
    x := x ||| (x <<< b)
    b := b * 2
  return x

-- Decoding: transpose low dimensions first. Then all active bits at
-- stage d are below n+2*d (also when q > n). Encoding: reverse order.
-- This order keeps the intermediates small for wide columns:
-- if d >> n, most plane pairs are zero (low index digits must be
-- compatible with a row index < n).
def transpose (encoding : Bool) (n depth : Nat) (a : Array Nat) : Array Nat := Id.run do
  let q := 1 <<< depth
  let mut a := a
  for k in [:depth] do
    let d := 1 <<< (if encoding then depth-1-k else k)
    let m := wave (n+2*d) d
    for i in [:q] do
      if i &&& d == 0 then
        let x := a[i]!
        let y := a[i+d]!
        if x != 0 || y != 0 then
          let z := ((x >>> d) ^^^ y) &&& m
          a := (a.set! i (x ^^^ (z <<< d))).set! (i+d) (y ^^^ z)
  return a

/-!
Codec for rows at stride q from i, each of q bits.
Bisect for large chunks. Tight inner loops operate on unboxed
machine words when possible.

A group is as many rows as fit a UInt64, or one per row for q > 64.
Both the bit size and the index stride of a group are that many times q.
-/

structure Group where
  q : Nat
  mask : Nat
  count : Nat
  bits : Nat
  low : UInt64

def group (q : Nat) : Group :=
  let count := max 1 (64/q)
  let m := mask q
  ⟨q, m, count, q * count, m.toUInt64⟩

-- Decode and encode one group (for q ≤ 64). UInt64 shifts are
-- modulo 64, so at q = 64 we use put only with count = 1.
def Group.put (g : Group) : (count i : Nat) → UInt64 → Array Nat → Array Nat
  | 0, _, _, a => a
  | k+1, i, z, a =>
    if h : i < a.size then
      let a := a.set i (z &&& g.low).toNat h
      g.put k (i+g.q) (z >>> g.q.toUInt64) a
    else a

def Group.get (g : Group) (a : Array Nat) : (count endIdx : Nat) → UInt64 → UInt64
  | 0, _, z => z
  | k+1, e, z =>
    let i := e-g.q
    let v := if h : i < a.size then a[i].toUInt64 &&& g.low else 0
    g.get a k i ((z <<< g.q.toUInt64) ||| v)

-- Decode low n groups to the rows at i + k*q in a, assuming
-- zeros at those locations. Ignore indices beyond array size.
def decode (g : Group) (n i x : Nat) (a : Array Nat) : Array Nat :=
  if x == 0 || n == 0 then a
  else if n ≤ 32 then
    let a :=
      if g.q ≤ 64 then g.put g.count i x.toUInt64 a
      else if h : i < a.size then a.set i (x &&& g.mask) h
      else a
    decode g (n-1) (i+g.bits) (x >>> g.bits) a
  else
    let lo := n/2
    let b := lo * g.bits
    let a := decode g lo i (x &&& mask b) a
    decode g (n-lo) (i+b) (x >>> b) a
termination_by n
decreasing_by all_goals simp_wf; grind

-- Encode n groups. Rows beyond array size are read as zero.
def encode (g : Group) (a : Array Nat) (n i : Nat) : Nat :=
  if n == 0 then 0
  else if n ≤ 32 then
    let x :=
      if g.q < 64 then (g.get a g.count (i+g.bits) 0).toNat
      else if h : i < a.size then
        let v := a[i]
        if v ≤ g.mask then v else v &&& g.mask
      else 0
    let y := encode g a (n-1) (i+g.bits)
    if y == 0 then x else x ||| (y <<< g.bits)
  else
    let lo := n/2
    let b := lo * g.bits
    let x := encode g a lo i
    let y := encode g a (n-lo) (i+b)
    if y == 0 then x else x ||| (y <<< b)
termination_by n
decreasing_by all_goals simp_wf; grind

def Group.size (g : Group) (n : Nat) := (n+g.bits-1)/g.bits

/-- Decode at most q planes; no high garbage on x. -/
def verticalDecode (n depth x : Nat) : Array Nat := Id.run do
  let q := 1 <<< depth
  let a := transpose false n depth (split n depth x #[])
  let mut rows := Array.replicate n 0
  let g := group q
  let r := g.size n
  for i in [:q] do
    rows := decode g r i a[i]! rows
  return rows

def verticalEncode (depth : Nat) (rows : Array Nat) : Nat := Id.run do
  let n := rows.size
  let q := 1 <<< depth
  let mut a := #[]
  let g := group q
  let r := g.size n
  for i in [:q] do
    a := a.push (encode g rows r i)
  return join n (transpose true n depth a) depth 0

def depth (w : Nat) := if w ≤ 1 then 0 else (w-1).log2 + 1

end Transpose

open Transpose

/-- Read n lanes of width w from vertical packed data (low n*w bits of x). -/
public def unpack (n w x : Nat) : Array Nat :=
  if n == 0 then #[]
  else if x == 0 then Array.replicate n 0
  else verticalDecode n (depth w) (x &&& mask (n*w))

/-- Vertically pack low w bits of each row. -/
public def pack (w : Nat) (xs : Array Nat) : Nat :=
  if w == 0 || xs.isEmpty then 0 else verticalEncode (depth w) xs &&& mask (xs.size*w)

end OAI.Tactic.SIMD
