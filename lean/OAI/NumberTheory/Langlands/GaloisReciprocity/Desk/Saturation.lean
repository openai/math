module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Desk.Pair
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Signal

/-!
# Pair horizons and saturation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Desk

open ArithmeticIntersections
open Filter
open scoped Topology

variable {t : Terrain} {D : Desk t}

/-- Pair wheel ranks average prime ranks on `n + (a,b)`, with prime log-weights.
`f` can define the summand by cases, ignoring bad primes. -/
def Pair.Horizon (q : D.Pair) (l : Ultrafilter ℤ) (a b : ℝ) : Prop :=
  ∀ (x : D.roll.pred Packet.Mat.one) (f : Nat.Primes → ℝ)
    (_ : ∀ p : t.good, f p = rk (x p)),
    Tendsto (fun n => ∑ p ∈ Fwd.primesIn t.good a b n, Fwd.weightP p * f p)
      l (𝓝 ((b - a) * rk (q.bridge x)))

/-- Saturation conclusions for the desk.
One pair has full optimality (weak as well as strong targets; weighted
optimization). Other pairs can obey prescribed short windows for
strong terms and have optimality at least for single strong targets. -/
structure Saturated (D : Desk t) : Prop where
  optimal : ∃ q : D.Pair, q.Optimal
  horizon : ∃ l : Ultrafilter ℤ, (l : Filter ℤ) ≤ atTop ∧
    ∀ a b : ℝ, a < b → b - a ≤ t.L → ∃ q : D.Pair, q.StrongOptimal ∧ q.Horizon l a b

end OAI.NumberTheory.Langlands.GaloisReciprocity.Desk
