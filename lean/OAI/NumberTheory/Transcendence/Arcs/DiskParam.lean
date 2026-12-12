module

public import OAI.NumberTheory.Transcendence.Arcs.Disk

/-! # Disk coordinates on K\SL₂(ℝ), complex normal form

If g z = a z + b conj(z) then the coordinate is b / a.
Our section `disk` chooses a positive real.
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.SL2
open Matrix Filter Topology
open scoped ComplexConjugate

variable (g h : G) (z : ℂ)

def alpha (g : G) : ℂ := (act g 1 - Complex.I * act g Complex.I) / 2
def beta (g : G) : ℂ := (act g 1 + Complex.I * act g Complex.I) / 2

def diskCoord (g : G) : ℂ := beta g / alpha g

@[fun_prop] lemma continuous_alpha : Continuous alpha := by unfold alpha; fun_prop

@[fun_prop] lemma continuous_beta : Continuous beta := by unfold beta; fun_prop

lemma alpha_re : (alpha g).re = (g 0 0 + g 1 1) / 2 := by
  simp [alpha, re_act, im_act]
lemma alpha_im : (alpha g).im = (g 1 0 - g 0 1) / 2 := by
  simp [alpha, re_act, im_act]
lemma beta_re : (beta g).re = (g 0 0 - g 1 1) / 2 := by
  simp [beta, re_act, im_act, sub_eq_add_neg]
lemma beta_im : (beta g).im = (g 1 0 + g 0 1) / 2 := by
  simp [beta, re_act, im_act]

lemma act_complex : act g z = alpha g * z + beta g * conj z := by
  apply Complex.ext <;>
    simp [re_act, im_act, alpha_re, alpha_im, beta_re, beta_im] <;> ring

lemma norm_alpha_beta : ‖alpha g‖ ^ 2 - ‖beta g‖ ^ 2 = 1 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, alpha_re, alpha_im, beta_re, beta_im]
  linear_combination SL2.det g

lemma norm_beta_lt_alpha : ‖beta g‖ < ‖alpha g‖ := by
  nlinarith [norm_alpha_beta g, norm_nonneg (alpha g), norm_nonneg (beta g)]

lemma alpha_ne_zero : alpha g ≠ 0 :=
  norm_pos_iff.mp <| lt_of_le_of_lt (norm_nonneg _) (norm_beta_lt_alpha g)

lemma diskCoord_lt : ‖diskCoord g‖ < 1 := by
  rw [diskCoord, norm_div]
  exact (div_lt_one (norm_pos_iff.mpr (alpha_ne_zero g))).mpr (norm_beta_lt_alpha g)

@[fun_prop] lemma continuous_diskCoord : Continuous diskCoord :=
  continuous_beta.div continuous_alpha alpha_ne_zero

lemma act_diskCoord : act g z = alpha g * (z + diskCoord g * conj z) := by
  rw [act_complex, diskCoord, mul_add, ← mul_assoc, mul_div_cancel₀ _ (alpha_ne_zero g)]

lemma alpha_beta_unique {a b : ℂ} (h : ∀ z, act g z = a*z + b*conj z) :
    alpha g = a ∧ beta g = b := by
  rw [alpha, beta, h, h]
  simp only [map_one, Complex.conj_I]
  constructor
  · linear_combination (b-a)/2 * Complex.I_sq
  · linear_combination (a-b)/2 * Complex.I_sq

lemma act_ext (hgh : ∀ z, act g z = act h z) : g = h := by
  apply SL2.ext
  · simpa [re_act] using congrArg Complex.re (hgh 1)
  · simpa [re_act] using congrArg Complex.re (hgh Complex.I)
  · simpa [im_act] using congrArg Complex.im (hgh 1)
  · simpa [im_act] using congrArg Complex.im (hgh Complex.I)

lemma alpha_beta_ext (ha : alpha g = alpha h) (hb : beta g = beta h) : g = h :=
  act_ext _ _ fun _ => by rw [act_complex, act_complex, ha, hb]

private lemma alpha_beta_mul :
    alpha (g*h) = alpha g * alpha h + beta g * conj (beta h) ∧
    beta (g*h) = alpha g * beta h + beta g * conj (alpha h) := by
  apply alpha_beta_unique
  intro z
  rw [act_mul_apply, act_complex, act_complex, map_add, map_mul, map_mul, starRingEnd_self_apply]
  ring

lemma alpha_mul : alpha (g*h) = alpha g * alpha h + beta g * conj (beta h) :=
  (alpha_beta_mul g h).1

lemma beta_mul : beta (g*h) = alpha g * beta h + beta g * conj (alpha h) :=
  (alpha_beta_mul g h).2

lemma diskCoord_mul :
    diskCoord (g*h) = (beta h + diskCoord g * conj (alpha h)) /
      (alpha h + diskCoord g * conj (beta h)) := by
  simp only [diskCoord, alpha_mul, beta_mul]
  symm
  rw [← mul_div_mul_left _ _ (alpha_ne_zero g)]
  simp_rw [mul_add, ← mul_assoc (alpha g) (beta g / alpha g), mul_div_cancel₀ _ (alpha_ne_zero g)]

@[simp] lemma alpha_rot (t : ℝ) : alpha (rot t) = Complex.exp (t*Complex.I) :=
  (alpha_beta_unique _ (b := 0) fun _ => by rw [act_rot, zero_mul, add_zero]).1

@[simp] lemma beta_rot (t : ℝ) : beta (rot t) = 0 :=
  (alpha_beta_unique _ (a := Complex.exp (t*Complex.I)) fun _ =>
    by rw [act_rot, zero_mul, add_zero]).2

@[simp] lemma diskCoord_rot (t : ℝ) : diskCoord (rot t) = 0 := by simp [diskCoord]

@[simp] lemma diskCoord_rot_mul (t : ℝ) : diskCoord (rot t * g) = diskCoord g := by
  rw [diskCoord_mul, diskCoord_rot]
  simp [diskCoord]

lemma norm_alpha_eq : ‖alpha g‖ = (Real.sqrt (1 - ‖diskCoord g‖ ^ 2))⁻¹ := by
  have ha := norm_ne_zero_iff.mpr (alpha_ne_zero g)
  rw [diskCoord, norm_div, div_pow, one_sub_div (pow_ne_zero _ ha), norm_alpha_beta, one_div,
    Real.sqrt_inv, Real.sqrt_sq (norm_nonneg _), inv_inv]

private lemma disk_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < 1 - ‖z‖ ^ 2 := by
  nlinarith [norm_nonneg z]

def diskMatrix (z : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹ • !![1 + z.re, z.im; z.im, 1 - z.re]

lemma diskMatrix_det {z : ℂ} (hz : ‖z‖ < 1) : (diskMatrix z).det = 1 := by
  have hd : (!![1 + z.re, z.im; z.im, 1 - z.re]).det = 1 - ‖z‖ ^ 2 := by
    rw [Matrix.det_fin_two, Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  rw [diskMatrix, det_smul, hd, Fintype.card_fin, inv_pow, Real.sq_sqrt (disk_pos hz).le,
    inv_mul_cancel₀ (disk_pos hz).ne']

def disk (z : ℂ) : G :=
  if h : ‖z‖ < 1 then ⟨diskMatrix z, diskMatrix_det h⟩ else 1

variable {z}

lemma val_disk (hz : ‖z‖ < 1) : (disk z).val =
    (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹ • !![1 + z.re, z.im; z.im, 1 - z.re] := by
  have h : disk z = (⟨diskMatrix z, diskMatrix_det hz⟩ : G) := dite_eq_left hz
  exact congrArg (fun M : G => M.val) h

lemma alpha_disk (hz : ‖z‖ < 1) :
    alpha (disk z) = ((Real.sqrt (1 - ‖z‖ ^ 2))⁻¹ : ℝ) := by
  apply Complex.ext
  · rw [alpha_re, val_disk hz, Complex.ofReal_re]; simp; ring
  · rw [alpha_im, val_disk hz, Complex.ofReal_im]; simp

lemma beta_disk (hz : ‖z‖ < 1) : beta (disk z) = alpha (disk z) * z := by
  rw [alpha_disk hz]
  apply Complex.ext
  · rw [beta_re, val_disk hz, Complex.re_ofReal_mul]; simp; ring
  · rw [beta_im, val_disk hz, Complex.im_ofReal_mul]; simp

lemma diskCoord_disk (hz : ‖z‖ < 1) : diskCoord (disk z) = z := by
  rw [diskCoord, beta_disk hz, mul_div_cancel_left₀ _ (alpha_ne_zero _)]

lemma act_disk (hz : ‖z‖ < 1) (v : ℂ) :
    act (disk z) v = (v + z * conj v) / Real.sqrt (1 - ‖z‖ ^ 2) := by
  rw [act_diskCoord, diskCoord_disk hz, alpha_disk hz, Complex.ofReal_inv,
    div_eq_inv_mul]

lemma continuousAt_disk (hz : ‖z‖ < 1) : ContinuousAt disk z := by
  have hy : Continuous (fun w : ℂ => !![1+w.re, w.im; w.im, 1-w.re]) := by
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  have hm : ContinuousAt diskMatrix z :=
    (((continuous_const.sub (continuous_norm.pow 2)).sqrt).continuousAt.inv₀
      (Real.sqrt_pos.mpr (disk_pos hz)).ne').smul hy.continuousAt
  refine Topology.IsInducing.subtypeVal.continuousAt_iff.mpr (hm.congr ?_)
  filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const hz]
    with w hw using (val_disk hw).symm

@[simp] lemma disk_zero : disk 0 = 1 := by
  apply act_ext
  intro z'
  rw [act_disk (by simp)]
  simp

lemma rot_arg_mul_disk : rot (alpha g).arg * disk (diskCoord g) = g := by
  apply act_ext
  intro z'
  rw [act_mul_apply, act_rot, act_diskCoord, diskCoord_disk (diskCoord_lt g),
    alpha_disk (diskCoord_lt g), ← norm_alpha_eq, ← mul_assoc, mul_comm _ (‖alpha g‖ : ℂ),
    Complex.norm_mul_exp_arg_mul_I, ← act_diskCoord]

lemma exists_rot_disk : ∃ θ z, ‖z‖ < 1 ∧ g = rot θ * disk z :=
  ⟨_,_,diskCoord_lt g,(rot_arg_mul_disk g).symm⟩

lemma disk_circleMap (θ : ℝ) :
    disk (circleMap 0 (3/5) θ) = Arcs.diskStep θ := by
  have hr : ‖circleMap 0 (3/5) θ‖ = 3/5 := by simp [circleMap]
  have hs : Real.sqrt (1 - (3/5)^2) = 4/5 := by
    rw [show (1 - ((3/5)^2 : ℝ)) = (4/5)^2 by norm_num, Real.sqrt_sq (by norm_num)]
  apply act_ext
  intro z'
  rw [act_disk (by rw [hr]; norm_num), hr, hs, Arcs.act_diskStep, circleMap]
  push_cast
  ring

end OAI.NumberTheory.Transcendence.SL2
