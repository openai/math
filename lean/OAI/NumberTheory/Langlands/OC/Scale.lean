module

public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Ordinary coordinates: scales

For Paper 1 Def. `amb:ordinary` and Thm `exist:prescribed`.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

/-- A coordinate ultrafilter and sequence of positive integers. -/
structure Scale where
  ι : Type
  U : Ultrafilter ι
  D : ι → ℕ
  D_pos i : 0 < D i
  grows : Tendsto D U atTop
  dvd (m : ℕ) : 0 < m → ∀ᶠ i in U, m ∣ D i

namespace Scale

variable (s : Scale)

def K (i : s.ι) : ℕ := s.D i ^ 2

lemma K_pos (i : s.ι) : 0 < s.K i := pow_pos (s.D_pos i) _

def lim (f : s.ι → ℝ) : ℝ := limUnder s.U f

end Scale

end OAI.NumberTheory.Langlands.OC
