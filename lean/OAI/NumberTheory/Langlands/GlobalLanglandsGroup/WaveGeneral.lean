module

public import OAI.NumberTheory.Langlands.MGL.Quot
public import OAI.NumberTheory.Langlands.HeightDefs
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Mass

/-!
# Weighted wave comparison

This and `WaveTotal`, `Transfer` are interfaces.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open MGL _root_.MeasureTheory
open scoped ENNReal

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

local notation "G" => MGL n (Adele F)

/-- Family rapid in space; no growth restriction in log determinant (real parameter). -/
structure IsWave (a : ℝ → G → ℂ) : Prop where
  continuous : Continuous (Function.uncurry a)
  rat (t) (γ : MGL n F) (h) : a t (rat γ * h) = a t h
  split (t u h) : a t (split n F u * h) = a t h
  rapid (T : Set ℝ) : IsCompact T → ∀ d : ℕ, ∃ C, ∀ t ∈ T, ∀ h,
    ‖a t h‖ * qheight (centered h) ^ d ≤ C

/-- Scalar component. -/
def scalarWave (a : ℝ → G → ℂ) (φ : G → ℂ) (t : ℝ) : ℂ :=
  ∫ h, a t h * φ h ∂autoMeasure n F

/-- A total energy gap. -/
def MassGap (a a' : ℝ → G → ℂ) (p p' : ℝ) (C : ℝ≥0∞) : Prop :=
  C * mass (autoMeasure n F) a' p' < mass (autoMeasure n F) a p

/-- Strict energy gap for two coefficients. -/
structure ScalarGap (f f' : ℝ → ℂ) (p p' : ℝ) (C : ℝ≥0∞) : Prop where
  continuous : Continuous f
  continuous' : Continuous f'
  lt : C * lineEnergy f' p' < lineEnergy f p

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
