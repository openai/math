module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Group.Matrix

/-! # Coordinates on SL₂(ℝ)

Public definitions for expanding arcs and related dynamics. See SL2 for theorems.
Matrices act on the left on columns. `geo` uses time base 2.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.SL2

open Matrix

abbrev G := SpecialLinearGroup (Fin 2) ℝ

def rot (t : ℝ) : G :=
  ⟨!![Real.cos t, -Real.sin t; Real.sin t, Real.cos t], by
    simpa [sq] using Real.cos_sq_add_sin_sq t⟩

def hor (r : ℝ) : G :=
  ⟨!![1, r; 0, 1], by simp⟩

def low (r : ℝ) : G :=
  ⟨!![1, 0; r, 1], by simp⟩

def geo (t : ℝ) : G :=
  SpecialLinearGroup.diag2 ((2 : ℝ) ^ t) (by positivity)

/-- ℝ² realized by ℂ. -/
def act (g : G) : ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap {
  toFun z := ⟨g 0 0 * z.re + g 0 1 * z.im, g 1 0 * z.re + g 1 1 * z.im⟩
  map_add' := by intros; apply Complex.ext <;> simp <;> ring
  map_smul' := by intros; apply Complex.ext <;> simp <;> ring
}

def stretch (g : G) : ℝ := ‖act g‖

open scoped Matrix.Norms.Elementwise in
/-- The elementwise (max) ambient distance on G. -/
scoped instance : MetricSpace G :=
  inferInstanceAs <| MetricSpace (Subtype _)

end OAI.NumberTheory.Transcendence.SL2
