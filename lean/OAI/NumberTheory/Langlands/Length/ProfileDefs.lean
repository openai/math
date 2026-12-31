module

public import OAI.NumberTheory.Langlands.DepthBasic
public import OAI.NumberTheory.Langlands.AbelLength
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Depth profiles and flatness

Definitions. See the modules-on-intervals calculus of Paper 1. Widths are real
numbers (clamping negatives to zero). The profile of a finite-length torsion
object is intended to give a distribution function for the "elementary divisor"
depths, represented as a decreasing right-continuous function on `[0,∞)`.
It is defined as the right derivative of the prefix length.

Profiles are for use when `DepthBounded` holds (typically, when there is some
finite rank ambient interval in the background). Balancedness of depth
and bounded growth are then automatic in all the intended applications.
Similarly an object is typically taken finite-width (killed by some depth).

Note: unrelated usage of "profile" in `OAI.NumberTheory.Langlands.Profile.Basic`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Length

open Depths

variable {C : Ac} [Abel C] [Depths C] (ℓ : Length C ℝ)

/-- Length of the quotient of `X` by its depth `t`. -/
def h (X : C) (t : ℝ) : ℝ := ℓ (T t X)

/-- The depth profile, right-continuous convention. Right derivative of `h`
under suitable hypotheses (`ℓ.DepthBounded`); here defined as a supremum of slopes.
Extended to negative inputs by the value at zero. -/
def profile (X : C) (t : ℝ) : ℝ :=
  ⨆ s : Set.Ioi (max t 0), (ℓ.h X s - ℓ.h X (max t 0)) / (s - max t 0)

/-- The depth quotient and the annihilator match in length.
Automatic in the central case (`TauDepth`). -/
class Balanced : Prop where
  sb_K (X : C) (t : ℝ) : ℓ.sb (K t X) = ℓ.h X t

/-- Standing assumptions for finite-rank intervals: depth acts in balanced
fashion with bounded growth (each object has its own bound). -/
class DepthBounded : Prop extends ℓ.Balanced where
  bound (X : C) : ∃ r : ℝ, ∀ t : ℝ, ℓ.h X t ≤ max t 0 * r

/-- Flat on the width `d`: killed there, with a constant profile up to that width.
Phrased using prefix lengths. -/
structure Flat (d : ℝ) (X : C) : Prop where
  killed : Killed d X
  linear : ∃ r : ℝ, ∀ t : ℝ, ℓ.h X t = max (min t d) 0 * r

end OAI.NumberTheory.Langlands.Length
