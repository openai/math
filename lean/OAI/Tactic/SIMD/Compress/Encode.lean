module

public import OAI.Tactic.SIMD.Compress.Plan
import OAI.Tactic.SIMD.Compress.Bits
import OAI.Tactic.SIMD.Compress.Slots

/-!
# Compressing big-natural literals

Look for groups of bit planes with few runs. Store the run starts
and the bits at those positions in a small number of periodic
tables. See `Decode` (kernel reductions) and `Slots` (sparse coding).

Also try simple short representations. Segment the planes by dynamic
programming with approximate costs; in particular we may propose plans
that don't work (slot placement can fail). In that case fall back to the
simple representations.
-/

namespace OAI.Tactic.SIMD.Compress

/-- Smallest period dividing 2^k, if any, for n ≥ 2^k. -/
def period? (x n : Nat) : (k : Nat) → Option Nat
  | 0 => if x == 0 || x == ones n then some 1 else none
  | k+1 =>
    let p := 2^(k+1)
    if x >>> p != x &&& ones (n-p) then none
    else some ((period? (x &&& ones p) p k).getD p)

/-- Try removing low zeros. -/
def trimmed (ρ n x : Nat) : Plan :=
  let p := Plan.raw x
  if x == 0 || x.toUInt64 != 0 then p
  else
    let k := (x ^^^ (x-1)).log2
    Plan.best ρ p (Plan.cat n k (.raw 0) (.raw (x >>> k)))

def simple (ρ n x : Nat) : Plan :=
  if x.log2 < 1024 then .raw x else
  let p := Plan.best ρ (trimmed ρ n x)
    (Plan.invert n (trimmed ρ n (invert n x)))
  if let some m := period? x n (n.log2-1) then
    Plan.best ρ p (Plan.cycle n m ((n-1).log2+1-m.log2) (x &&& ones m))
  else p

structure Row where
  x : Nat
  /-- run starts -/
  boundaries : Nat
  basic : Plan
  deriving Inhabited

partial def rows (ρ n count x : Nat) (acc : Array Row) : Array Row :=
  if count ≤ 1 then
    let b := ((x ^^^ (x <<< 1)) &&& ones n) ||| 1
    acc.push ⟨x, b, simple ρ n x⟩
  else
    let i := count/2
    let acc := rows ρ n i (x &&& ones (i*n)) acc
    rows ρ n (count-i) (x >>> (i*n)) acc

/-- Estimated score to try a bundle with k runs.
Assume three tables in most cases. -/
def estimate (ρ n len k : Nat) :=
  let tables := if k ≤ 20 then 1 else 3
  let slots := 13*k/10 + (if tables == 1 then 132 else 25)
  let depth := (n*tables/slots).log2+1
  let disk := slots*(depth+len)+4000*tables+2000
  -- Representative table: account also for some inefficiency in expansion.
  let m := (n*11/10) >>> depth
  disk*ρ + Plan.runsCost n len + tables*Plan.tableCost len m depth

/-- Keep bundles short; e.g. decoder concatenation loop is quadratic
in bundle length. -/
def maxLen : Nat := 14

structure Entry where
  score : Nat
  /-- 0 for a single basic plane; otherwise try bundle -/
  len : Nat
  deriving Inhabited

/-- Try bundling when we give some weight to disk. Grow candidate
bundles backwards from each row, stopping for high density. -/
def segment (ρ n : Nat) (rs : Array Row) : Array Entry := Id.run do
  let masks := Bits.masks n
  let mut dp : Array Entry := #[⟨0,0⟩]
  for i in [:rs.size] do
    let mut best : Entry := ⟨dp[i]!.score + rs[i]!.basic.score ρ, 0⟩
    if ρ ≥ 32 && n ≥ 8192 then
      let mut b := 0
      let mut k := 0
      for l in [:min maxLen (i+1)] do
        let b' := b ||| rs[i-l]!.boundaries
        if b != b' then
          b := b'
          k := masks.pop b
        if k*10 > n*4 then break
        let s := dp[i-l]!.score + estimate ρ n (l+1) k
        if s < best.score then best := ⟨s,l+1⟩
    dp := dp.push best
  return dp

structure Part where
  bits : Nat
  data : Plan
  deriving Inhabited

partial def assemble (ps : Array Part) (i count : Nat) : Part :=
  if count ≤ 1 then ps[i]!
  else
    let m := count/2
    let a := assemble ps i m
    let b := assemble ps (i+m) (count-m)
    let bits := a.bits+b.bits
    ⟨bits, Plan.cat bits a.bits a.data b.data⟩

def bundle (ρ n : Nat) (rs : Array Row) : Plan :=
  let p := (assemble (rs.map fun r => ⟨n, r.basic⟩) 0 rs.size).data
  let b := rs.foldl (fun b r => b ||| r.boundaries) 0
  let pos := Bits.positions n b
  if let some ts := Slots.code n (rs.map (·.x)) pos then
    Plan.best ρ p (Plan.runs n ts rs.size)
  else p

partial def parts (ρ n : Nat) (rs : Array Row) (dp : Array Entry)
    (end_ : Nat) (acc : List Part) : List Part :=
  if end_ == 0 then acc
  else
    let l := dp[end_]!.len
    if l == 0 then
      parts ρ n rs dp (end_-1) (⟨n, rs[end_-1]!.basic⟩::acc)
    else
      let i := end_-l
      parts ρ n rs dp i (⟨n*l, bundle ρ n (rs.extract i end_)⟩::acc)

/-- Propose a compressed term. Weight `ρ` on disk bits vs decoding
work. Hint `n` for bit-plane length (0 if unknown). -/
public def plan (ρ n x : Nat) : Plan :=
  let w := x.log2+1
  -- Keep decode operations at reasonable bit widths; conversely,
  -- group very short planes to limit per-plane overhead.
  let n :=
    if n == 0 || n > 1048576 then min w 262144
    else if n < 16384 then min w ((65536/n)*n)
    else min w n
  let rs := rows ρ n ((w+n-1)/n) x #[]
  let dp := segment ρ n rs
  let ps := (parts ρ n rs dp rs.size []).toArray
  (assemble ps 0 ps.size).data

end OAI.Tactic.SIMD.Compress
