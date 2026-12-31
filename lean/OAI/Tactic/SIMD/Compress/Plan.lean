module

public import OAI.Tactic.SIMD.Compress.Decode

/-!
Plans and cost model for natural-number terms.

* `disk`: approximate bits on disk for syntax and literals. Assume
  some sharing of boilerplate.
* `cost`: approximate work to reduce a term in the kernel, along
  the lines of backend "work" units (total bit length of intermediate
  results plus an allowance for scalar overhead).

No correctness dependence on estimates.
-/

public section
namespace OAI.Tactic.SIMD.Compress

inductive Piece where
  | raw (x : Nat)
  | cat (n : Nat) (lo hi : Piece)
  | invert (n : Nat) (p : Piece)
  | cycle (n m k x : Nat)
  | runs (n : Nat) (ts : List Table) (count : Nat)
  deriving Inhabited

structure Plan where
  piece : Piece
  disk : Nat
  cost : Nat
  deriving Inhabited

namespace Plan

def score (p : Plan) (ρ : Nat) := p.disk * ρ + p.cost

def best (ρ : Nat) (p q : Plan) :=
  if p.score ρ ≤ q.score ρ then p else q

def raw (x : Nat) : Plan :=
  let len := x.log2
  { piece := .raw x
    disk := if len < 32 then 300 else len+1700
    cost := if len < 64 then 0 else len+20_000 }

def cat (n i : Nat) (lo hi : Plan) : Plan :=
  match hi.piece with
  | .raw 0 => lo
  | _ =>
    { piece := .cat i lo.piece hi.piece
      disk := lo.disk+hi.disk+700
      cost := lo.cost+hi.cost+2*n+40_000 }

def invert (n : Nat) (p : Plan) : Plan :=
  { piece := .invert n p.piece
    disk := p.disk+500
    cost := p.cost+3*n+40_000 }

def cycle (n m k x : Nat) : Plan :=
  let p := raw x
  { piece := .cycle n m k x
    disk := p.disk+1500
    cost := p.cost+10*n+100_000+40_000*k }

/-- Reduction overhead for one table. -/
def tableCost (count m d : Nat) :=
  let w := m <<< d
  let small := m ≤ 400
  let scatter :=
    if small then 14*w + d*130_000
    else 12*w + d*(110_000 + 20_000*d) + d*d*m/2
  let payload :=
    6*w + m*count/2 + 130_000 + (if small then 50_000 else d*40_000)
  3*w + 500_000 + scatter + count*payload

def runsCost (n count : Nat) :=
  4*n + 500_000 + count*((6+count)*n+130_000)

def runs (n : Nat) (ts : List Table) (count : Nat) : Plan :=
  let disk := ts.foldl (fun sum t => sum + (raw t.data).disk + 2200) 1500
  let cost := ts.foldl (fun sum t => sum + tableCost count t.period t.depth) (runsCost n count)
  ⟨.runs n ts count, disk, cost⟩

end Plan
end OAI.Tactic.SIMD.Compress
