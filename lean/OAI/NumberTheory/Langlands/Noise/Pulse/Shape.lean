module

public import OAI.Probability.Langlands.Cov.Size
import OAI.Probability.Langlands.Cov.Smooth
import OAI.Probability.Langlands.Cov.LDL

/-!
# Scalar pulse covariances
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Noise.Pulse

open Probability.Langlands.Cov Filter
open scoped _root_.Matrix _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius Topology

local notation "mat" => Matrix Unit Unit ℂ

/-- Scalar block. -/
def cell (z : ℂ) : mat := Matrix.of fun _ _ ↦ z

theorem norm_cell (z : ℂ) : ‖cell z‖ = ‖z‖ := by
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  simp [Matrix.frobenius_norm_sq, cell]

/-- Input covariance; source at log scale `-t`, receiver at zero. -/
def joint (t : ℝ) : Point (Unit ⊕ Unit) :=
  (diag (fun _ ↦ -t)).prod (diag (fun _ ↦ 0))

theorem joint_eq (t : ℝ) : joint t = (scale (-t) (1 : Point Unit)).prod 1 := by
  rw [joint, scale_one]
  exact congrArg _ diag_zero

/-- Receiver log-scale after shear. -/
def reg (t : ℝ) (z : ℂ) : ℝ := Real.log (1 + Real.exp (-2*t)*‖z‖^2) / 2

theorem reg_nonneg (t z) : 0 ≤ reg t z :=
  div_nonneg (Real.log_nonneg (le_add_of_nonneg_right (by positivity))) (by norm_num)

theorem reg_le (t z) : reg t z ≤ Real.exp (-2*t)*‖z‖^2/2 := by
  unfold reg
  gcongr
  exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)

variable {z : ℂ} {t : ℝ}

theorem reg_small (ht : 0 ≤ t) (hz : ‖z‖ ≤ 3) : reg t z ≤ 5 := by
  apply (reg_le ..).trans
  apply le_trans _ (show (1:ℝ)*3^2/2 ≤ 5 by norm_num)
  gcongr
  exact Real.exp_le_one_iff.mpr (by linarith)

open scoped ComplexConjugate in
theorem orthogonalize (ht : 0 ≤ t) (hz : ‖z‖ ≤ 3) :
    ∃ (w : ℂ) (Q : Point Unit), ‖w‖ ≤ 3 ∧
      upper (cell w) • (lower (cell z) • joint t) = Q.prod (diag (fun _ ↦ reg t z)) := by
  let v := Real.exp (2 * (-t))
  let c := 1 + v*‖z‖^2
  have vp : 0 < v := Real.exp_pos _
  have hv : v ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hc : 1 ≤ c := le_add_of_nonneg_right (by positivity)
  have cp : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have cv : Real.exp (2 * reg t z) = c := by
    unfold reg
    rw [show -2*t = 2*(-t) by ring, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact Real.exp_log cp
  have ec : z * (v : ℂ) * conj z + 1 = (c : ℂ) := by
    rw [mul_right_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    unfold c
    push_cast
    ring
  let w := conj (-(z * v) / c)
  have nw : ‖w‖ ≤ 3 := by
    simp only [w, RCLike.norm_conj, norm_div, norm_neg, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg vp.le, Real.norm_of_nonneg cp.le]
    rw [div_le_iff₀ cp]
    exact mul_le_mul hz (hv.trans hc) vp.le (by norm_num)
  have hw : z * v + (c : ℂ) * conj w = 0 := by
    rw [show conj w = _ from starRingEnd_self_apply _,
      mul_div_cancel₀ _ (by exact_mod_cast cp.ne'), add_neg_cancel]
  let R := upper (cell w) • (lower (cell z) • joint t)
  have hd : R.val.toBlocks₂₁ = 0 ∧ R.snd = diag (fun _ ↦ reg t z) := by
    rw [Point.ext_iff, Point.val_snd]
    unfold R
    rw [joint_eq, scale_one]
    simp only [Point.val_smul, Point.val_prod, Point.val_one, coe_upper, coe_lower,
      Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_one, Matrix.conjTranspose_zero,
      Matrix.fromBlocks_multiply, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one]
    constructor <;>
      ext ⟨⟩ ⟨⟩ <;>
      simp [Matrix.mul_apply, cell, cv]
    · rw [← ec] at hw; simpa [v] using hw
    · simpa [v] using ec
  exact ⟨w, R.fst, nw, (Point.eq_prod R hd.1).trans (congrArg _ hd.2)⟩

theorem small_joint (ht : 0 ≤ t) :
    SmallPt (Real.exp (2*t) + 1) (joint t) := by
  have h : SmallPt 1 (1 : Point Unit) := by simpa using (SmallPt.one (ι := Unit))
  rw [joint_eq]
  convert (h.scale (show |-t| ≤ t by simp [abs_of_nonneg ht])).prod h using 1
  simp

theorem small_lower_joint (ht : 0 ≤ t) (hz : ‖z‖ ≤ 3) :
    SmallPt ((Real.exp (2*t) + 1) * 5^2) (lower (cell z) • joint t) := by
  refine (small_joint ht).smul ((Short.lower _).mono ?_)
  simp [norm_cell]
  linarith

/-- Normalize the shear by the source scale. -/
theorem dist_joint_normalize (t z) :
    dist (joint t) (lower (cell z) • joint t) =
      dist (joint 0) (lower (Real.exp (-t) • cell z) • joint 0) := by
  rw [joint_eq, joint_eq, neg_zero, scale_zero, Point.dist_comm, ← dist_scale t, scale_smul,
    scale_prod, ← scale_add, add_neg_cancel, scale_zero, dist_lower_prod_scale, Point.dist_comm]

open scoped _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius in
private theorem smooth_lower :
    ContDiff ℝ 1 (fun M : mat ↦ (lower M : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ)) := by
  let L : mat →ₗ[ℝ] Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ :=
    { toFun := fun M ↦ Matrix.fromBlocks 0 0 M 0
      map_add' := by simp [Matrix.fromBlocks_add]
      map_smul' := by simp [Matrix.fromBlocks_smul] }
  convert L.toContinuousLinearMap.contDiff.add (contDiff_const (c := Matrix.fromBlocks 1 0 0 1))
    using 1
  funext M
  change Matrix.fromBlocks 1 0 M 1 = Matrix.fromBlocks 0 0 M 0 + _
  rw [Matrix.fromBlocks_add]
  simp

open scoped _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius in
theorem dist_joint_bound :
    ∃ δ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (z : ℂ), Real.exp (-t) * ‖z‖ ≤ δ →
      dist (joint t) (lower (cell z) • joint t) ≤ C * (Real.exp (-t) * ‖z‖) := by
  have h : ContDiffAt ℝ 1 (fun M : mat ↦ (lower M • joint 0).val) 0 :=
    contDiffAt_smul smooth_lower.contDiffAt contDiffAt_const
  obtain ⟨C,hC,S,hS,hh⟩ := exists_dist_bound h
  obtain ⟨δ,hd,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hS
  refine ⟨δ,hd,C,hC,fun t z htz ↦ ?_⟩
  rw [dist_joint_normalize]
  have hm : Real.exp (-t) • cell z ∈ S := hb (by simpa [norm_smul, norm_cell] using htz)
  simpa [norm_smul, norm_cell] using hh _ (mem_of_mem_nhds hS) _ hm

end OAI.NumberTheory.Langlands.Noise.Pulse
