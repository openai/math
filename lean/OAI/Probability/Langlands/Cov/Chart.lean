module

public import OAI.Probability.Langlands.Cov.Defs
public import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

/-!
# Covariance chart, geodesics and distance

Our chart `exp` sends a Hermitian matrix to the exponential of **twice**
that matrix. Thus `log` is **half** matrix logarithm. The distance from
the identity covariance is the Hilbert–Schmidt norm of this log.
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.Cov

open scoped Matrix ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped MatrixOrder Matrix.Norms.L2Operator in
private theorem exp_nonneg (H : Herm ι) : 0 ≤ NormedSpace.exp H.val :=
  IsSelfAdjoint.exp_nonneg H.isHermitian

open scoped MatrixOrder Matrix.Norms.Frobenius NumberTheory.Langlands.Matrix.Norms.Frobenius in
theorem posDef_exp (H : Herm ι) : (NormedSpace.exp H.val).PosDef := by
  exact Matrix.isStrictlyPositive_iff_posDef.mp <|
    (NormedSpace.isUnit_exp _).isStrictlyPositive (exp_nonneg H)

/-- Chart at identity (matrix exponential of twice the argument). -/
def exp (H : Herm ι) : Point ι :=
  ⟨_, posDef_exp ((2 : ℝ) • H)⟩

theorem val_exp (H : Herm ι) :
    (exp H).val = NormedSpace.exp ((2 : ℝ) • H.val) := rfl

open scoped Matrix.Norms.Frobenius NumberTheory.Langlands.Matrix.Norms.Frobenius in
@[fun_prop] theorem continuous_exp : Continuous (exp (ι := ι)) := by
  rw [Point.isEmbedding_val.continuous_iff]
  exact NormedSpace.exp_continuous.comp (Herm.continuous_val.const_smul (2 : ℝ))

@[simp] theorem exp_zero : exp (0 : Herm ι) = 1 := Point.ext <| by simp [val_exp]

open scoped MatrixOrder Matrix.Norms.L2Operator in
private theorem inverse_exists :
    ∃ f : Point ι → Herm ι, Continuous f ∧ Function.LeftInverse f exp ∧
      Function.RightInverse f exp := by
  let g : Point ι → Herm ι := fun Q ↦ Herm.mk (CFC.log Q.val) IsSelfAdjoint.log
  have h : Continuous g := by
    have hv : Topology.IsEmbedding (Herm.val (ι := ι)) := Topology.IsEmbedding.subtypeVal
    rw [hv.continuous_iff]
    exact CFC.continuousOn_log.comp_continuous Point.continuous_val
      (fun Q ↦ ⟨Q.posDef.isHermitian, Q.isUnit⟩)
  refine ⟨fun Q ↦ (2 : ℝ)⁻¹ • g Q, h.const_smul (2 : ℝ)⁻¹, fun H ↦ ?_, fun Q ↦ ?_⟩
  · have aux : g (exp H) = (2 : ℝ) • H :=
      Herm.ext (CFC.log_exp _ (((2 : ℝ) • H).isHermitian))
    dsimp only
    rw [aux, inv_smul_smul₀ (by norm_num)]
  · apply Point.ext
    rw [val_exp, Herm.val_smul, smul_inv_smul₀ (by norm_num)]
    exact CFC.exp_log _ Q.posDef.isStrictlyPositive

/-- Inverse chart (half the matrix logarithm). -/
def log : Point ι → Herm ι := Function.invFun exp

theorem log_spec : Continuous (log (ι := ι)) ∧ Function.LeftInverse log (exp (ι := ι)) ∧
    Function.RightInverse log (exp (ι := ι)) := by
  obtain ⟨f, hc, hl, hr⟩ := inverse_exists (ι := ι)
  have : log = f := funext fun Q ↦ hl.injective <|
    (Function.rightInverse_invFun hr.surjective Q).trans (hr Q).symm
  rw [this]
  exact ⟨hc, hl, hr⟩

@[fun_prop] theorem continuous_log : Continuous (log (ι := ι)) := log_spec.1

@[simp] theorem log_exp (H : Herm ι) : log (exp H) = H := log_spec.2.1 H

@[simp] theorem exp_log (Q : Point ι) : exp (log Q) = Q := log_spec.2.2 Q

@[simp] theorem log_one : log (1 : Point ι) = 0 := by rw [← exp_zero, log_exp]

/-- Positive real powering of covariances (also defined at zero and negative powers). -/
def pow (Q : Point ι) (t : ℝ) : Point ι :=
  exp (t • log Q)

/-- Positive square root. -/
def root (Q : Point ι) : Point ι := pow Q (1 / 2)

/-- Positive square root regarded as a frame (F), such that (Q=FF^*). -/
def Point.frame (Q : Point ι) : Frame ι := (root Q).unit

/-- Line through (P,Q), parametrized affinely with (P) at zero, (Q) at one. -/
def line (P Q : Point ι) (t : ℝ) : Point ι :=
  P.frame • pow (P.frame⁻¹ • Q) t

/-- Midpoint. -/
def mid (P Q : Point ι) : Point ι := line P Q (1 / 2)

instance : Dist (Point ι) where
  dist P Q := ‖log (P.frame⁻¹ • Q)‖

theorem dist_eq (P Q : Point ι) : dist P Q = ‖log (P.frame⁻¹ • Q)‖ := rfl

end OAI.Probability.Langlands.Cov
