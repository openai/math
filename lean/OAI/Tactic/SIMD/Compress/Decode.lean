module

/-!
# Compressing big-natural literals: decoding operations

Used to build terms of type Nat standing for particular large
naturals; no decoding properties are needed. Goal: curtail disk
usage while allowing cheap reduction in the kernel.

Main format: several bit planes as a bundle; on each run all planes
are constant. Sparse storage of run starts and their associated values.
-/

@[expose] public section
namespace OAI.Tactic.SIMD.Compress

def ones (n : Nat) : Nat :=
  Nat.sub (Nat.shiftLeft 1 n) 1

def cat (n lo hi : Nat) : Nat :=
  Nat.lor lo (Nat.shiftLeft hi n)

def invert (n x : Nat) : Nat :=
  Nat.xor x (ones n)

/-- Repeat an m-bit pattern 2^k times. -/
def times (m x : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat) x fun k y =>
    Nat.lor y (Nat.shiftLeft y (Nat.shiftLeft m k))

/-- For narrow patterns, a shortcut via geometric series. -/
def duplicate (m : Nat) : Nat → Nat → Nat :=
  cond (Nat.ble m 400)
    (fun p k =>
      let z := Nat.shiftLeft p (Nat.shiftLeft m k)
      Nat.div (Nat.sub z p) (ones m))
    (times m)

def cycle (n m k x : Nat) : Nat :=
  Nat.land (ones n) (duplicate m x k)

/-- Indicator of locations i + m*q[i], given k packed planes of q
(least significant first). One location per residue i < m. -/
def scatter (m q : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat) (ones m) fun k x =>
    let p := Nat.land (ones m) (Nat.shiftRight q (Nat.mul m k))
    let y := Nat.land x (duplicate m p k)
    Nat.lor (Nat.xor x y) (Nat.shiftLeft y (Nat.shiftLeft m k))

/-- Table of sparse locations, tagged by bits. Packed `data` has
`depth` location planes for scatter (may indicate out of bounds,
meaning vacant), followed by payload planes; each plane has
`period` bits. -/
structure Table where
  period : Nat
  depth : Nat
  data : Nat

/-- Functions to extract tagged subsets. -/
structure Tags where
  starts : Nat
  marked : Nat → Nat

def tags (n : Nat) : List Table → Tags
  | [] => ⟨0, fun _ => 0⟩
  | t :: ts =>
    let acc := tags n ts
    let m := t.period
    let d := t.depth
    let k := Nat.mul m d
    let q := Nat.land t.data (ones k)
    let s := Nat.land (scatter m q d) (ones n)
    ⟨Nat.lor acc.starts s, fun j =>
      let p := Nat.land (Nat.shiftRight t.data (Nat.add k (Nat.mul m j))) (ones m)
      Nat.lor (acc.marked j) (Nat.land (duplicate m p d) s)⟩

/-- Spread each marked bit through its run. `gaps` is the
complement of the start-of-run mask; `v` some subset of starts.
Think of adding two bitmasks: `gaps | v` and `v`. Carry propagates
unchanged at gap bits; at starts it is reset to the value bit. -/
def spread (gaps v : Nat) : Nat :=
  Nat.shiftRight (Nat.xor (Nat.add gaps (Nat.shiftLeft v 1)) gaps) 1

/-- A bundle of planes of length `n`. -/
def runs (n : Nat) (ts : List Table) : Nat → Nat :=
  let t := tags n ts
  let gaps := invert n t.starts
  Nat.rec (motive := fun _ => Nat) 0 fun j x =>
    cat (Nat.mul j n) x (spread gaps (t.marked j))

end OAI.Tactic.SIMD.Compress
