module

public import OAI.Tactic.SIMD.Compress.Decode
import OAI.Tactic.SIMD.Transpose

/-!
# Sparse mask compression through periodic tables

Assign every exception (set bit at position i) to a table, using slot
i mod m, storing quotient i/m in bit planes. Empty slots use an
out-of-range quotient. Thus `scatter` produces those exceptions in
range; vertically slicing these tables also fits well with our bit sizes.

Try to place by cuckoo-style insertion: a displaced position next tries
the following table, cyclically. Use only a limited effort; if placement
fails (e.g. collisions even across the tuple of residues), that's fine:
we can try different periods or skip compression.
-/

namespace OAI.Tactic.SIMD.Compress.Slots

structure Block where
  len : Nat
  off : Nat
  deriving Inhabited

partial def place (n : Nat) (pos periods : Array Nat) : Option (Array Table) := do
  let mut total := 0
  let mut blocks := #[]
  for m in periods do
    blocks := blocks.push (Block.mk m total)
    total := total + m
  let mut slots := Array.replicate total n

  let mut table := 0
  let mut budget := pos.size * 5
  for p in pos do
    let mut x := p
    let mut ttl := if blocks.size == 1 then 0 else 1000
    repeat
      let b := blocks[table]!
      let i := b.off + x % b.len
      let old := slots[i]!
      slots := slots.set! i x
      table := if table+1 == blocks.size then 0 else table+1
      if old == n then break
      if ttl == 0 || budget == 0 then return ← none
      ttl := ttl-1
      budget := budget-1
      x := old

  return blocks.map fun b =>
    let m := b.len
    let extra := (n+m-1)/m
    let d := extra.log2 + 1
    let qs := (slots.extract b.off (b.off + m)).map fun x =>
      if x == n then extra else x/m
    ⟨m, d, pack d qs⟩

def bump (m : Nat) (avoid := 1) : Nat := Id.run do
  -- Try for periods without common small factors.
  for d in [:64] do
    if (m+d).gcd (2310*avoid) == 1 then return m+d
  return m

def shape (x y z : Nat) : Array Nat :=
  let i := bump x
  let j := bump y i
  #[i, j, bump z (i*j)]

/-- Try to total about 25% more slots than positions, preferring
"harmony" between a table length and power-of-two expansion to n.
For example, at depth d the minimum period is ceil(n / (2^d − 1)).
Find two successive such choices around our target average size;
mix to get close and adjust. -/
def tuned (n k : Nat) : Array Nat :=
  let goal := k*5/4 + 8
  let m := goal / 3
  let depth := ((n+m-1)/m).log2 + 1
  let lower (d : Nat) :=
    let t := max 1 (2^d - 1)
    max 2 ((n+t-1)/t)
  let lo := lower depth
  let hi := lower (depth-1)
  let a := if hi + 2*lo ≤ goal then hi else lo
  let b := if a + hi + lo ≤ goal then hi else lo
  let c := max lo (goal - a - b)
  let c := if 11*c > 10*hi then max c hi else c
  shape a b c

def solve (n : Nat) (pos : Array Nat) : Option (Array Table) :=
  let k := pos.size
  place n pos #[bump (k*14/10+127)] <|>
  (if k ≤ 200 then
    let i := bump (k+50)
    place n pos #[i, bump (i+10) i]
   else none) <|>
  place n pos (tuned n k) <|>
  place n pos (shape (k/3+11) (k/2+7) (k*57/100+3))

/-- Fold a mask by residue modulo m. -/
def fold (m : Nat) : (d : Nat) → Nat → Nat
  | 0, x => x
  | d+1, x =>
    let w := m <<< d
    fold m d ((x &&& ones w) ||| (x >>> w))

/-- Since each residue has a unique marked position (possibly
out of bounds), to fill a payload plane, intersect the original
data with the scatter mask then fold. -/
def tagged (xs : Array Nat) (t : Table) : Table := Id.run do
  let m := t.period
  let d := t.depth
  let start := scatter m t.data d
  let mut payload := 0
  for j in [:xs.size] do
    let p := fold m d (xs[j]! &&& start)
    payload := cat (m*j) payload p
  return { t with data := cat (m*d) t.data payload }

/-- Try coding run starts and their tags. -/
public def code (n : Nat) (xs pos : Array Nat) : Option (List Table) := do
  let ts ← solve n pos
  return ts.toList.map (tagged xs)

end OAI.Tactic.SIMD.Compress.Slots
