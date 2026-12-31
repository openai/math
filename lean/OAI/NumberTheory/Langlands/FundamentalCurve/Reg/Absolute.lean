module

public import OAI.NumberTheory.Langlands.MotionReg
public import OAI.NumberTheory.Langlands.MotionMeasure
public import OAI.NumberTheory.Langlands.TimeGroup.Cylinder
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Defs
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # Absolute wave formula -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reg

open _root_.MeasureTheory TimeGroup

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  [Wave K]

/-- Wave on the full group as integrated regularized contact. -/
class Absolute : Prop where
  wave {f : TimeGroup K → ℂ} : CylTest f →
    Wave.L K f = ∫ x, x.reg f ∂placeMeasure K

end OAI.NumberTheory.Langlands.FundamentalCurve.Reg
end

/-! # Scalar calibration bump -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reg

open scoped ContDiff

private def b : ContDiffBump (0 : ℝ) where
  rIn := 1/4
  rOut := 1/2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def bump (t : ℝ) : ℂ := b t

@[simp] lemma bump_zero : bump 0 = 1 := by
  rw [bump, b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le), Complex.ofReal_one]

lemma bump_even (t : ℝ) : bump (-t) = bump t := by simp [bump, b.neg]

lemma bump_vanish {t : ℝ} (ht : 1/2 ≤ |t|) : bump t = 0 := by
  rw [bump, b.zero_of_le_dist (by simpa [b] using ht), Complex.ofReal_zero]

lemma bump_smooth : ContDiff ℝ ∞ bump :=
  Complex.ofRealCLM.contDiff.comp b.contDiff

lemma bump_hasCompactSupport : HasCompactSupport bump :=
  b.hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero

lemma bump_bound : ∃ C : ℝ, ∀ t, ‖bump t - bump 0‖ ≤ C * |t| := by
  obtain ⟨C,hC⟩ := bump_smooth.lipschitzWith_of_hasCompactSupport
    bump_hasCompactSupport (by simp)
  exact ⟨C,fun t => by simpa only [sub_zero, Real.norm_eq_abs, dist_eq_norm] using hC.dist_le_mul t 0⟩

@[expose] def Calibrated (K : Type*) [Group K] [TopologicalSpace K] [MeasurableSpace K]
    [Wave K] : Prop :=
  Wave.L K (fun z => bump z.1.toAdd) = 2 * archDist 0 bump

end OAI.NumberTheory.Langlands.FundamentalCurve.Reg
