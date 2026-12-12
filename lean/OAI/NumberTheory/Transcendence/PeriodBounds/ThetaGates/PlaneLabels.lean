module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.SignReversal

/-!
# Plane labels

Common label coordinates for the theta matrix and the excursion setup.
Pairs in paper order (`false`, `true`).
-/

@[expose] public section

noncomputable section

open Metric Filter Set
open scoped Matrix MatrixGroups Topology UpperHalfPlane

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

abbrev Plane (R : Type*) := Bool → R

def LZ (R : Type*) [CommRing R] : SL(2,ℤ) →* Matrix Bool Bool R :=
  motion.comp (Matrix.SpecialLinearGroup.map (Int.castRingHom R))

def LPerm (R : Type*) [CommRing R] : SL(2,ℤ) →* Equiv.Perm (Plane R) :=
  (MulAction.toPermHom (Matrix Bool Bool R)ˣ _).comp (LZ R).toHomUnits

theorem LPerm_apply {R : Type*} [CommRing R] (γ : SL(2,ℤ)) (v : Plane R) :
    LPerm R γ v = (LZ R γ) *ᵥ v := rfl

def Z (τ : ℍ) (v : Plane ℝ) : ℂ := v false + (τ:ℂ) * v true

def bracket (v w : Plane ℝ) : ℝ := v false * w true - v true * w false

def inc (v : Plane ℤ) : Plane ℝ := fun i => v i

def red (n : ℕ) (v : Plane ℤ) : Plane (ZMod n) := fun i => v i

def gap (v : Plane ℝ) : ℝ := infDist v (range inc)

end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates
