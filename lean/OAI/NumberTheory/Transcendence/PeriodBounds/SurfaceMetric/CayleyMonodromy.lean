module

public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.DiskFields

/-!
# Integral Cayley monodromy at level four

In particular a fixed geometric level, irrespective of radix.
See also `SurfaceMetric.Rudder` for the modular curve.
Sources as in Vector.Bearing etc.; credit draft and prior work.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Helm

open Matrix
open scoped MatrixGroups

local notation "Sl" => SL(2, ℝ)
local notation "Γ" => CongruenceSubgroup.Gamma 4
local notation "Q" => Bool × Bool

def C : Two :=
  twoByTwo 1 (-Complex.I) 1 Complex.I

/-- Conjugate by the matrix C displayed in §L6b. -/
def cConj (g : Sl) : Two :=
  C * reindex finTwoEquiv finTwoEquiv (g.val.map Complex.ofReal) * C⁻¹

def Gaussian (M : Two) : Prop :=
  ∀ i j, ∃ a : GaussianInt, (a : ℂ) = M i j

def IntegerMatrix (N : Matrix (Q) (Q) ℝ) : Prop :=
  ∃ T : Matrix (Q) (Q) ℤ, T.map Int.cast = N

/-- Integral elimination of denominators by level four, with
both standard (C) and elliptic-motion (normalized) conventions. -/
structure Four : Prop extends Rotation where
  standard_inv : C⁻¹ * C = 1
  twice : Gaussian ((2 : ℂ) • C⁻¹)
  change_frame (g : Sl) : cConj g = signature * wireRot g * signature
  signature_sq : signature * signature = 1
  standard (γ : Γ) :
    Gaussian (cConj γ.val) ∧ IntegerMatrix (realify (cConj γ.val))
  motion_basis (γ : Γ) :
    Gaussian (wireRot γ.val) ∧ IntegerMatrix (realify (wireRot γ.val))
  labels : ∃ L : (Γ) →* Matrix (Q) (Q) ℤ,
    ∀ γ, (L γ).map Int.cast = labelRot γ.val

end OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Helm
