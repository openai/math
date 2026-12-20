module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import OAI.NumberTheory.RankCircuits.XL.Auto.GL2Topology

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

namespace Arch

/-- Smooth, with support bounded above. We call them profiles. -/
structure Profile where
  val : ℝ → ℝ
  smooth : ContDiff ℝ ∞ val
  tail : ∀ᶠ x in atTop, val x = 0

instance : CoeFun Profile (fun _ ↦ ℝ → ℝ) := ⟨Profile.val⟩

/-- Parabolic integral on a radial profile. -/
def shell (𝕜 : Type*) [Norm 𝕜] [MeasureSpace 𝕜] (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ u : 𝕜, f (x + ‖u‖^2)

end Arch

open Arch

structure Knob where
  /-- Common Abel function and central bump -/
  curve : ℝ → ℝ
  curve_smooth : ContDiff ℝ ∞ curve
  curve_compact : HasCompactSupport curve
  curve_even : curve.Even
  curve_nonneg : ∀ t, 0 ≤ curve t
  curve_one : (∫ t, curve t) = 1
  /-- Real weight 0 radial profile -/
  realEven : Profile
  /-- Real weight 1 radial profile -/
  realOdd : Profile
  /-- Complex radial profile -/
  complexEven : Profile
  abel_realEven : ∀ t, shell ℝ realEven (2 * Real.cosh t) = curve t
  abel_realOdd : ∀ t,
    2 * Real.cosh (t/2) * shell ℝ realOdd (2 * Real.cosh t) = curve t
  abel_complexEven : ∀ t, shell ℂ complexEven (2 * Real.cosh (t/2)) = curve t

namespace Arch

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Dimension of the local field, in real-valued formulas. -/
def dim (𝕜 : Type*) [RCLike 𝕜] : ℝ := Module.finrank ℝ 𝕜

/-- Matrix "height": squared Frobenius norm normalized by determinant. -/
def radial (g : GL2 𝕜) : ℝ :=
  (‖g.a‖^2 + ‖g.b‖^2 + (‖g.c‖^2 + ‖g.d‖^2)) / ‖(det g : 𝕜)‖

/-- Log-central coordinate. -/
def depth (g : GL2 𝕜) : ℝ := dim 𝕜 / 2 * Real.log ‖(det g : 𝕜)‖

/-- Twice the complex-linear coefficient of a real matrix, normalized by determinant. -/
def spin (g : GL2 ℝ) : ℂ :=
  (((g.a : ℂ) + g.d) + (g.c - (g.b : ℂ)) * Complex.I)
    / (Real.sqrt ‖(det g : ℝ)‖ : ℂ)

/-- Basic recipe for densities from a profile, with optional weight factor.
The Haar normalization constant will be applied separately.
-/
def recipe (h : Knob) (p : Profile) (α : GL2 𝕜 → ℂ) (g : GL2 𝕜) : ℂ :=
  (h.curve (depth g) : ℂ) * (p (radial g) : ℂ) * α g

/-- Restrict to positive determinant at the real place. -/
def onPos (α : GL2 ℝ → ℂ) (g : GL2 ℝ) : ℂ :=
  if 0 < (det g : ℝ) then α g else 0

end Arch

namespace Knob

/-- Unnormalized real kernel: sum of even and odd parts. -/
def realKernel (h : Knob) : GL2 ℝ → ℂ :=
  recipe h h.realEven (onPos (fun _ ↦ 1)) + recipe h h.realOdd (onPos spin)

/-- Unnormalized complex kernel. -/
def complexKernel (h : Knob) : GL2 ℂ → ℂ :=
  recipe h h.complexEven (fun _ ↦ 1)

/-- Desired total mass after normalization (not the target eigenvalue). -/
def mass (h : Knob) : ℝ := ∫ t, Real.exp (-t / 2) * h.curve t

end Knob

end OAI.NumberTheory.RankCircuits.LT
