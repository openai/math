module
public import OAI.Tactic.SIMD.Transpose

namespace OAI.Tactic.SIMD
namespace BenesGenerator

/- Endpoint position 2*i+s, i wire, s side (0 source / 1 destination).
Each endpoint stores opposite endpoint position, plus a visited epoch
bit and the control bit from its switch at last visit. -/

abbrev Edges := Array UInt32

theorem idx_ok {a : Edges} {i : USize} (h : i < a.usize) : i.toNat < a.size := by
  apply Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h)
  simp only [Array.usize]
  exact Nat.mod_le ..

@[inline] def get (a : Edges) (i : USize) : USize :=
  if h : i < a.usize then (a.uget i (idx_ok h)).toUSize else 0

@[inline] def set (a : Edges) (i x : USize) : Edges :=
  if h : i < a.usize then a.uset i x.toUInt32 (idx_ok h) else a

def mark : USize := 0x40000000
def posMask : USize := mark - 1

/-- Arrive at an endpoint along an edge. Its assigned bit is 0 for arrival
at source, 1 for arrival at dest (thus outgoing edge at switch gets the
other bit). Update both entries of this switch: flip iff arrival position
bit differs from assigned bit. Opposite endpoint indices update too by
using same assigned bit. Continue with outgoing edge to its old opposite
endpoint. -/
def walk (epoch d flagShift : USize) : Nat → USize → Edges → Edges
  | 0, _, a => a
  | t+1, i, a =>
    let x := get a i
    let j := i ^^^ d
    let y := get a j
    let keep := posMask ^^^ d
    if x &&& mark == epoch then a
    else if j ≥ a.usize then -- unpaired end (source)
      set a i ((x &&& keep) ||| epoch)
    else
      let bit := (0 - (i &&& 1)) &&& d
      let flip := (i &&& d) ^^^ bit
      let tag := epoch ||| (flip <<< flagShift)
      let a := set a (i ^^^ flip) ((x &&& keep) ||| bit ||| tag)
      let a := set a (j ^^^ flip) ((y &&& keep) ||| (bit ^^^ d) ||| tag)
      walk epoch d flagShift t (y &&& posMask) a

def layer (n k : Nat) (a : Edges) : Edges := Id.run do
  let epoch := if k%2 == 0 then mark else 0
  let gap := 1 <<< k
  let d := (2*gap).toUSize
  let keep := posMask ^^^ d
  let flagShift := (30-k).toUSize
  let mut a := a
  -- Paths first. Depart from unpaired destination (assigned bit 0).
  for r in [n-gap:n] do
    let i := 2*r.toUSize+1
    if (i ^^^ d) ≥ a.usize then
      let j := get a i &&& posMask
      a := set a i ((j &&& keep) ||| epoch)
      a := walk epoch d flagShift (2*n) j a
  -- Start cycles at arrivals to upper destination positions.
  -- This leaves this rear switch unflipped; in particular in the
  -- last dimension, rear switches are unused as subnets have size ≤2.
  for r in [:n] do
    let i := 2*r.toUSize+1
    if i &&& d != 0 then
      a := walk epoch d flagShift (2*n) i a
  return a

/-- Gather 63 controls starting at row i (or fewer at the end).
Choose source for lower pair positions, destination for upper. -/
def word (a : Edges) (k : USize) : Nat → USize → UInt64 → UInt64
  | 0, _, acc => acc
  | t+1, i, acc =>
    let x := get a (2*i + ((i >>> k) &&& 1))
    word a k t (i+1) ((acc >>> 1) ||| ((x.toUInt64 >>> 31) <<< 62))

def plane (a : Edges) (k : USize) (words i : Nat) : Nat :=
  if words ≤ 16 then Id.run do
    let mut x := 0
    for t in [:words] do
      let z := (word a k 63 ((i+words-1-t)*63).toUSize 0).toNat
      if x == 0 then x := z else x := (x <<< 63) ||| z
    return x
  else
    let lo := words/2
    let x := plane a k lo i
    let y := plane a k (words-lo) (i+lo)
    if y == 0 then x else x ||| (y <<< (lo*63))
termination_by words
decreasing_by all_goals simp_wf; omega

def initial (src : Array Nat) : Edges := Id.run do
  let n := src.size
  let mut a : Edges := Array.replicate (2*n) 0
  for r in [:n] do
    let s := src[r]!
    assert! s < n
    let i := 2*r.toUSize+1
    let j := 2*s.toUSize
    assert! get a j == 0
    a := set a i j
    a := set a j i
  return a

def generate (src : Array Nat) : List Nat := Id.run do
  let n := src.size
  assert! n ≤ 536870912
  let mut a := initial src
  let mut ctrl := []
  let depth := if n ≤ 1 then 0 else (n-1).log2 + 1
  for k in [:depth] do
    a := layer n k a
    ctrl := plane a k.toUSize ((n+62)/63) 0 :: ctrl
  return ctrl.reverse

end BenesGenerator

/-- Build controls for `Vertical.benes` given a permutation as source indices
(i.e. `src[i]` is the wire destined for `i`). Use moderate sizes as
elsewhere in SIMD (see `SIMD.Backend`); also assumes at most 2^29 wires. -/
public def benesCtrl (src : Array Nat) : List Nat :=
  BenesGenerator.generate src

end OAI.Tactic.SIMD
