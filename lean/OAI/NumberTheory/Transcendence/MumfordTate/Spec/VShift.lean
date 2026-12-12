module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VFlag
import OAI.NumberTheory.Transcendence.Groups.Structure.NilExp
import OAI.NumberTheory.Transcendence.Shared.Grid.Matrix
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Matrix shifts and high coordinates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec

open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.Operator

variable {r n : Type} [Fintype r] [DecidableEq n] [Fintype n]
  (N : r → Mat n) (z w : r → ℂ)

section
omit [DecidableEq n] [Fintype n]

lemma pencil_add : pencil N (z+w) = pencil N z + pencil N w := by
  simp [pencil, add_smul, Finset.sum_add_distrib]

lemma pencil_smul (c : ℂ) : pencil N (c • z) = c • pencil N z := by
  simp [pencil, Finset.smul_sum, smul_smul]

@[simp] lemma pencil_zero : pencil N 0 = 0 := by simp [pencil]
lemma pencil_neg : pencil N (-z) = -(pencil N z) := by simp [pencil]

lemma pencil_single [DecidableEq r] (i : r) (c : ℂ) :
    pencil N (Pi.single i c) = c • N i := by simp [pencil, Pi.single_apply]

end

def pencilL : (r → ℂ) →L[ℂ] Mat n :=
  LinearMap.toContinuousLinearMap
  { toFun := pencil N
    map_add' := pencil_add N
    map_smul' c z := pencil_smul N z c }

omit [DecidableEq n] [Fintype n] in
lemma pencilL_apply : pencilL N z = pencil N z := rfl

lemma commute_pencil_right {x : Mat n} (h : ∀ i, Commute x (N i)) :
    Commute x (pencil N z) :=
  Commute.sum_right _ _ _ fun i _ => (h i).smul_right _

lemma shift_unit : IsUnit (shift N z) := Matrix.isUnit_exp _

lemma shift_neg : shift N (-z) = (shift N z)⁻¹ := by
  rw [shift, shift, pencil_neg, Matrix.exp_neg]

@[simp] lemma shift_zero : shift N 0 = 1 := by simp [shift]

lemma analytic_shift : AnalyticAt ℂ (shift N) z :=
  (exp_analytic _).comp ((pencilL N).analyticAt _)

lemma deriv_shift_zero : HasFDerivAt (shift N) (pencilL N) 0 := by
  have h : HasFDerivAt exp (1 : Mat n →L[ℂ] Mat n) (pencilL N 0) := by
    rw [map_zero]; exact hasFDerivAt_exp_zero
  exact h.comp 0 (pencilL N).hasFDerivAt

namespace Pairing

variable {B : Pairing n}

lemma Skew.exp {x : Mat n} (hx : B.Skew x) : B.Isom (exp x) := by
  have c : xᴴ = B.Q * (-x) * B.Q⁻¹ := by
    apply B.isUnit.mul_left_inj.mp
    rw [mul_assoc _ (B.Q⁻¹), mat_inv_mul B.isUnit, mul_one, mul_neg]
    exact eq_neg_of_add_eq_zero_left hx
  rw [Isom, ← Matrix.exp_conjTranspose, c, Matrix.exp_conj _ _ B.isUnit,
    mul_assoc _ (B.Q⁻¹) B.Q, mat_inv_mul B.isUnit, mul_one,
    Matrix.exp_neg, mul_assoc, mat_inv_mul (Matrix.isUnit_exp x), mul_one]

namespace Logs

variable {N}

lemma nil_pencil (h : B.Logs N) : IsNilpotent (pencil N z) :=
  Commute.isNilpotent_sum (fun i _ => (h.nil i).smul _)
    (fun i j _ _ => ((h.comm i j).smul_left _).smul_right _)

lemma pencil_comm (h : B.Logs N) : Commute (pencil N z) (pencil N w) :=
  commute_pencil_right N w fun i => (commute_pencil_right N z (h.comm i)).symm

lemma shift_add (h : B.Logs N) : shift N (z+w) = shift N z * shift N w := by
  rw [shift, pencil_add, Matrix.exp_add_of_commute _ _ (h.pencil_comm z w)]
  rfl

lemma shift_eq_sum (h : B.Logs N) :
    shift N z = ∑ k ∈ Finset.range (Fintype.card n),
      (k.factorial : ℂ)⁻¹ • pencil N z ^ k :=
  Grid.exp_of_pow_zero ℂ (Groups.isNilpotent_iff_pow_card.mp (h.nil_pencil z))

lemma skew_pencil (h : B.Logs N) (u : r → ℝ) : B.Skew (pencil N fun i => u i) := by
  rw [Skew, pencil, conjTranspose_sum, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  rw [conjTranspose_smul, smul_mul_assoc, mul_smul_comm, Complex.star_def,
    Complex.conj_ofReal, ← smul_add, h.skew, smul_zero]

lemma isom_shift (h : B.Logs N) (u : r → ℝ) : B.Isom (shift N fun i => u i) :=
  (h.skew_pencil u).exp

end Logs

end Pairing

variable {z w}

open Complex (I)

omit [Fintype r] in
lemma norm_qexp (z : r → ℂ) (i : r) :
    ‖qexp z i‖ = Real.exp (-(2*Real.pi*(z i).im)) := by
  simp [qexp_apply, Complex.norm_exp]

omit [Fintype r] in
lemma qexp_eq_iff :
    qexp z = qexp w ↔ ∀ i, ∃ k : ℤ, z i = w i + k := by
  simp only [funext_iff, qexp_apply, Complex.exp_eq_exp_iff_exists_int]
  apply forall_congr'
  intro i
  apply exists_congr
  intro k
  rw [mul_comm (k : ℂ), ← mul_add]
  exact mul_right_inj' (by simp [Real.pi_ne_zero])

omit [Fintype r] in
lemma exists_qexp {q : r → ℂ} (hq : ∀ i, q i ≠ 0) :
    ∃ z, qexp z = q ∧ ∀ i, |(z i).re| ≤ 1 := by
  have h : 0 < 2 * Real.pi := by positivity
  have hn : (2 : ℂ) * Real.pi ≠ 0 := by exact_mod_cast h.ne'
  refine ⟨fun i => -I * Complex.log (q i) / ↑(2*Real.pi), ?_, ?_⟩
  · funext i
    rw [qexp_apply]
    refine Eq.trans (congrArg Complex.exp ?_) (Complex.exp_log (hq i))
    push_cast
    rw [← mul_div_assoc, div_eq_iff hn]
    linear_combination -2 * Real.pi * Complex.log (q i) * Complex.I_sq
  · intro i
    rw [Complex.div_ofReal_re]
    simp
    rw [abs_div, abs_of_pos h, div_le_one h]
    rw [Complex.log_im]
    linarith [Complex.abs_arg_le_pi (q i)]

lemma high_iff {c : ℝ} :
    High c z ↔ ‖qexp z‖ < Real.exp (-(2 * Real.pi * c)) := by
  rw [pi_norm_lt_iff (by positivity)]
  simp only [norm_qexp, Real.exp_lt_exp, neg_lt_neg_iff,
    mul_lt_mul_iff_right₀ (show 0 < 2 * Real.pi by positivity)]
  rfl

lemma analytic_qexp (z : r → ℂ) : AnalyticAt ℂ qexp z := by
  unfold qexp
  rw [Complex.exp_eq_exp_ℂ]
  apply AnalyticAt.pi (f := fun i (z : r → ℂ) => exp ((2 * Real.pi * I) * z i))
  intro i
  exact (exp_analytic _).comp (analyticAt_const.mul ((ContinuousLinearMap.proj i : (r → ℂ) →L[ℂ] ℂ).analyticAt _))

lemma isOpen_high (c : ℝ) : IsOpen {z : r → ℂ | High c z} := by
  simp_rw [high_iff]
  exact isOpen_lt (continuous_iff_continuousAt.mpr fun z =>
    (analytic_qexp z).continuousAt).norm continuous_const

lemma tendsto_qexp : Tendsto qexp (deep r) (𝓝 0) := tendsto_comap

lemma eventually_high (c : ℝ) : ∀ᶠ z in deep r, High c z := by
  simp_rw [high_iff, ← mem_ball_zero_iff]
  exact tendsto_qexp.eventually (Metric.ball_mem_nhds _ (by positivity))

lemma deep_im (i : r) : Tendsto (fun z => (z i).im) (deep r) atTop :=
  tendsto_atTop.2 fun c => (eventually_high c).mono fun _ h => (h i).le

lemma tendsto_deep_iff {α : Type*} {l : Filter α} {f : α → r → ℂ} :
    Tendsto f l (deep r) ↔ ∀ i, Tendsto (fun x => (f x i).im) l atTop := by
  refine ⟨fun h i => (deep_im i).comp h, fun h =>
    tendsto_comap_iff.mpr (tendsto_pi_nhds.mpr fun i => ?_)⟩
  rw [Pi.zero_apply, tendsto_zero_iff_norm_tendsto_zero]
  simp only [Function.comp_apply, norm_qexp]
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((h i).const_mul_atTop (by positivity : 0 < 2 * Real.pi))

lemma eventually_deep_iff {P : (r → ℂ) → Prop} :
    (∀ᶠ z in deep r, P z) ↔ ∃ c, ∀ z, High c z → P z := by
  constructor
  · intro h
    obtain ⟨ε,hε,he⟩ := ((Metric.nhds_basis_ball.comap qexp).eventually_iff).mp h
    obtain ⟨c,hc⟩ := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (by positivity : 0 < 2 * Real.pi))).eventually
        (gt_mem_nhds hε) |>.exists
    exact ⟨c, fun z hz => he (mem_ball_zero_iff.mpr ((high_iff.mp hz).trans hc))⟩
  · rintro ⟨c,h⟩
    exact (eventually_high c).mono h

omit [Fintype r] in
lemma High.mono {c c' : ℝ} (h : High c z) (le : c' ≤ c) : High c' z :=
  fun i => le.trans_lt (h i)

end OAI.NumberTheory.Transcendence.MumfordTate.Spec
