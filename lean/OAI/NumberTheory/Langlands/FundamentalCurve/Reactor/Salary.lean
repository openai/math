module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Tests
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
Quantities in the signed moment comparison.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reactor

open Entangle MeasureTheory

/-- Triples in order (11,22,12). -/
abbrev Mat3 := Fin 3 → ℝ

/-- Read a triple on a two-block test, ignoring block 1. -/
def read3 (g : Mat3) : Pay where
  toFun T := g 0 * T 0 0 0 + g 1 * T 0 1 1 + g 2 * (T 0 0 1 + T 0 1 0)
  map_add' := by intros; simp; ring
  map_smul' := by intros; simp; ring

lemma read3_apply (g : Mat3) (T : Test₂) :
    read3 g T = g 0 * T 0 0 0 + g 1 * T 0 1 1 + g 2 * (T 0 0 1 + T 0 1 0) := rfl

/-- Add the diagonal (N,-N). -/
def shift3 (N : ℤ) (T : Mat3) : Mat3 := ![N + T 0, - (N:ℝ) + T 1, T 2]

def det3 (T : Mat3) : ℝ := T 0 * T 1 - (T 2)^2

def adj3 (T : Mat3) : Mat3 := ![T 1, T 0, - T 2]

def inv3 (T : Mat3) : Mat3 := (det3 T)⁻¹ • adj3 T

def weight (N : ℤ) (T : Mat3) : ℝ := - det3 (shift3 N T)

variable {Ω : Type}

/-- Target income after grading with labels g,T and nonnegative score h.
Its matrix is g − h (diag(N,-N)+T)⁻¹. -/
def salary (N : ℤ) (g T : Ω → Mat3) (h : Ω → ℝ) (ω : Ω) : Pay :=
  read3 (g ω - h ω • inv3 (shift3 N (T ω)))

variable [MeasurableSpace Ω]

/-- Weight by absolute determinant (for sufficiently large |N|). -/
def salaryMeasure (μ : Measure Ω) (N : ℤ) (T : Ω → Mat3) : Measure Ω :=
  μ.withDensity (fun ω => ENNReal.ofReal (weight N (T ω)))

/-- Euler cost compared against the income law. Use with N = signed σ n. -/
def salaryCost (μ : Measure Ω) (β : ℝ) (σ : Bool) (n : ℕ) (g : Ω → Mat3) : ℝ :=
  (n:ℝ)^2 * ∫ ω,
    read3 (g ω) (x σ + dummy) * read3 (g ω) (y σ) -
      β * read3 (g ω) (z σ)^2 ∂μ

end OAI.NumberTheory.Langlands.FundamentalCurve.Reactor
