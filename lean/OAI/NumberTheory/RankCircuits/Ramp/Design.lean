module

public import OAI.NumberTheory.RankCircuits.Leaf.Tree
public import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open Leaf

namespace Design

/-- Number of lazy smoothing (post-prelude) steps at each refinement is
`R ^ 10` for `R := 2 ^ bias`. The step sizes halve from
2^targets (an initial value for the induction) down to 1. -/
structure Schedule where
  targets : ℕ
  bias : ℕ

namespace Schedule
variable (q : Schedule)

def R : ℕ := 2 ^ q.bias
def length := q.targets + q.R ^ 10
def rounds := q.targets * q.length

/-- Single averaging step: at scalar locations x, x+r, x+2r,
take center value towards midpoint of outside values,
fraction 2^(-b). -/
structure Tap where
  r : ℕ
  b : ℕ

/-- During pre-smoothing take coarse then successively finer
steps down to the mesh; then many lazy steps at target. -/
def tap (t : ℕ) : Tap :=
  let k := q.targets - (t / q.length + 1)
  let j := t % q.length
  if j < q.targets then
    ⟨if j ≤ k then 2 ^ (k - j) else 0,1⟩
  else
    ⟨2 ^ k, q.bias⟩

namespace Tap
variable (u : Tap)

def depth := u.b + 1

/-- The low bits of a leaf form the outermost choices. On the
exceptional branch where all b hold/move bits are zero, get
the two outside leaves; otherwise use center. -/
def offset (i : ℕ) :=
  if i % 2 ^ u.b ≠ 0 then u.r
  else if i / 2 ^ u.b = 0 then 0
  else 2 * u.r

end Tap

def deep : ℕ → ℕ
  | 0 => 0
  | t+1 => (q.tap t).depth + deep t

def depth := q.deep q.rounds

def offsets : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t+1, i =>
    let n := 2 ^ (q.tap t).depth
    (q.tap t).offset (i % n) + offsets t (i / n)
end Schedule

/-- m is a cap on delay. -/
def tree (k : ℕ) (b : Schedule) (_m : ℕ) : Tree :=
  (Tree.uniform b.depth).append (Tree.uniform k)

def delay (b : Schedule) (m i : ℕ) := min m (b.offsets b.rounds i)

theorem delay_le (b : Schedule) (m i) : delay b m i ≤ m := min_le_left ..

/-- Full position (in mesh units). -/
def stamp (k : ℕ) (b : Schedule) (m i : ℕ) :=
  delay b m (i % 2 ^ b.depth) + min (i / 2 ^ b.depth) (2 ^ k)

theorem stamp_le k b m i : stamp k b m i ≤ m + 2^k :=
  Nat.add_le_add (delay_le ..) (min_le_right ..)

theorem avg_stamp k b m (f : ℕ → ℝ) :
    (tree k b m).avg (fun i => f (stamp k b m i)) =
    (Tree.uniform b.depth).avg (fun i =>
      (Tree.uniform k).avg (fun j => f (delay b m i + j))) := by
  rw [tree, Tree.avg_append]
  apply Tree.avg_congr; intro i hi
  apply Tree.avg_congr; intro j hj
  simp only [stamp, Tree.size, Tree.depth_uniform] at hi hj ⊢
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,
    Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hi,
    zero_add,min_eq_left hj.le]

end Design

end OAI.NumberTheory.RankCircuits.Ramp
