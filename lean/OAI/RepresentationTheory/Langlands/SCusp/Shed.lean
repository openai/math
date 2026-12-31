module

public import OAI.RepresentationTheory.Langlands.SCusp.Dapple
public import Mathlib.Topology.Algebra.Group.Units

/-!
# Compact norm stabilizers
-/

@[expose] public section

noncomputable section

namespace OAI.RepresentationTheory.Langlands.SCusp

open NumberTheory.Langlands

open IsLocalRing

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {n : Type} [Fintype n] [DecidableEq n]


omit [Fintype n] [DecidableEq n] in
lemma compact_clears (w z : n → ℝ) (t : ℝ) :
    IsCompact {A : M n K | Clears w z t A} := by
  simp_rw [clears_iff]
  have h (i j) : IsCompact {x : K | ‖x‖ ≤ radius K (cost w z t i j)} := by
    simpa only [Metric.closedBall,dist_zero_right] using
      isCompact_closedBall (0 : K) (radius K (cost w z t i j))
  exact isCompact_pi_infinite fun i => isCompact_pi_infinite (h i)

def roof (w : n → ℝ) : Submonoid (M n K) where
  carrier := {A | Clears w w 0 A}
  one_mem' := Film.one.clears
  mul_mem' := by
    rintro x y ⟨_,hx⟩ ⟨_,hy⟩
    have h := hx.mul hy
    rw [add_zero] at h
    exact h.clears

def shed (w : n → ℝ) : Subgroup (GP n K) :=
  (roof w).units

lemma compact_shed (w : n → ℝ) : IsCompact (shed (K := K) w : Set (GP n K)) :=
  Submonoid.units_isCompact (compact_clears w w 0)

end OAI.RepresentationTheory.Langlands.SCusp
