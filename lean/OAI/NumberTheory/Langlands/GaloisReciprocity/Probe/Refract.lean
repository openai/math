module

public import OAI.NumberTheory.Langlands.SU2.NoseDefs
public import OAI.NumberTheory.Langlands.FiniteTime
public import OAI.NumberTheory.Langlands.UpperRam
public import OAI.MeasureTheory.Langlands.HaarProb
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Finite-place cost read off the real character
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe

scoped instance compactSpace_ram {W : Type} [Group W] [TopologicalSpace W]
    [WeilDegree W] [UpperRam W] (r : ℝ) :
    CompactSpace (UpperRam.ram (W := W) r) :=
  isCompact_iff_compactSpace.mp (UpperRam.compact_ram W r)

namespace Refract

open MeasureTheory.Langlands

open HasTime WeilDegree UpperRam _root_.MeasureTheory

variable {W : Type} [Group W] [TopologicalSpace W] [WeilDegree W]

/-- Geometric-power sample at a point of inertia. -/
def scan (j : ℕ) (u : inertia W) : W :=
  u.val * ((frob W)⁻¹ ^ j)

lemma continuous_scan (j) : Continuous (scan (W := W) j) :=
  continuous_subtype_val.mul continuous_const

lemma deg_scan (j) (u : inertia W) : deg (scan j u) = -(j : ℤ) := by
  simp [scan, show deg u.val = 0 from u.prop]

variable (θ : W × SU2 → ℝ)

/-- Extract WD kernel character. -/
def kernel (w : W) : ℝ :=
  SU2.nose (time w) (fun x => θ (w, x))

variable [MeasurableSpace W] [BorelSpace W]

/-- Euler coefficient. -/
def beta (j : ℕ) : ℝ :=
  ∫ u : inertia W, kernel θ (scan j u) ∂haarProb _

variable [UpperRam W]

/-- Ramification codimension. -/
def defect (r : ℝ) : ℝ :=
  θ 1 - ∫ u : ram (W := W) r, θ (u.val, 1) ∂haarProb _

/-- Conductor. -/
def cond : ℝ :=
  θ 1 - beta θ 0 + ∫ r in Set.Ioi (0 : ℝ), defect θ r

/-- Regularity and positivity. -/
structure Visible : Prop where
  continuous : Continuous θ
  continuous_kernel : Continuous (kernel θ)
  integrable : IntegrableOn (defect θ) (Set.Ioi 0)
  beta_le : beta θ 0 ≤ θ 1
  bound (u : inertia W) : θ (u.val, 1) ≤ θ 1

end Refract
end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
