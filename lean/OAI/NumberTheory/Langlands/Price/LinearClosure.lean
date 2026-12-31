module

public import OAI.NumberTheory.Langlands.Price.LinearDisk.LinearAPI
import OAI.NumberTheory.Langlands.Price.Propagation
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Sharp affine disk estimate

Let `S` be the best slope bound of the affine disk, in units of mass at 0.
At radius `r` with `r S < 1`, phase displacement is bounded by
`d := arcsin(r S) / π`. For any narrow object, varying the direction
to cancel the charge component and testing in this band gives (after
cut induction)

  r S ≤ 1 − (cos(π d)) K

with K > 0 a lower bound on mass ratio. As `r S` approaches one
this would force K → 0. Thus on the open unit disk `S ≤ 1`.
-/

section

namespace OAI.NumberTheory.Langlands.Price

open Filter Topology Metric
open scoped Real

variable {C : TriCat.{0}} {P : ℂ → Price C} {W : C → ℂ}

private lemma cancel {r : ℝ} (r0 : 0 ≤ r) (w : ℂ) (p : ℝ) :
    ∃ z : ℂ, ‖z‖ ≤ r ∧ turnRe p (z * w) = -(r * ‖w‖) := by
  by_cases h : w = 0
  · exact ⟨0, by simpa, by simp [h]⟩
  refine ⟨-(((r * ‖w‖ : ℝ) : ℂ) * ray p) / w, ?_, ?_⟩
  · rw [norm_div, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      norm_ray, mul_one, abs_of_nonneg (by positivity),
      mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr h)]
  · rw [div_mul_cancel₀ _ h, turnRe_neg, turnRe_ofReal_mul, turnRe_ray]
    simp

private lemma slope_disp {r d K : ℝ} (r0 : 0 ≤ r) (d0 : 0 ≤ d) (d1 : d < 1/2)
    (hd : ∀ z, ‖z‖ ≤ r → (P 0).Disp (P z) d)
    (hm : ∀ z, ‖z‖ ≤ r → ∀ X, K * (P 0).mass X ≤ (P z).mass X)
    (hw : ∀ z, ‖z‖ ≤ r → ∀ X, (P z).Z X = (P 0).Z X + z * W X)
    (X) :
    r * ‖W X‖ ≤ (1 - Real.cos (π*d) * K) * (P 0).mass X := by
  have t : Continuous (fun b => (1 - Real.cos (π*b) * K) * (P 0).mass X) := by fun_prop
  refine ge_of_tendsto (t.continuousWithinAt (s := Set.Ioi d) (x := d)) ?_
  filter_upwards [Ioo_mem_nhdsGT d1] with b hb
  have b0 := d0.trans hb.1.le
  refine (P 0).induction (R := fun X => r * ‖W X‖ ≤ _ * (P 0).mass X)
    (sub_pos.mpr hb.1) ?_ ?_ X
  · intro p q X _ pq i
    obtain ⟨z,zr,c⟩ := cancel r0 (W X) p
    have ⟨h,l⟩ := (hd z zr).ioc i
    have test := (P z).cos_mass_le (p := p) b0 hb.2
      ⟨(P z).high_ge ((P z).high_mono h (by linarith [hb.1])),
       (P z).low_mono l (by linarith)⟩
    rw [hw z zr, turnRe_add, c] at test
    have pos := cos_pi_mul_pos ((abs_of_nonneg b0).trans_lt hb.2)
    linarith [(P 0).turnRe_le_mass p X, mul_le_mul_of_nonneg_left (hm z zr X) pos.le]
  · have n : ‖(r:ℂ)‖ = r := by simp [abs_of_nonneg r0]
    have eq (X) : r * ‖W X‖ = ‖(P r).Z X - (P 0).Z X‖ := by
      rw [hw _ n.le, add_sub_cancel_left, norm_mul, n]
    intro p A X B i a b
    rw [(P 0).mass_split i, mul_add]
    refine le_trans ?_ (add_le_add a b)
    rw [eq, eq, eq, (P r).add i.ext, (P 0).add i.ext, add_sub_add_comm]
    exact norm_add_le ..

/-- Sharp affine estimate on a disk. -/
theorem linear_disk (W : C → ℂ)
    (hp : ContinuousOn P (ball 0 1))
    (hw : ∀ z, ‖z‖ < 1 → ∀ X, (P z).Z X = (P 0).Z X + z * W X) :
    ∀ X, ‖W X‖ ≤ (P 0).mass X := by
  have hb : (P 0).HasBound (fun X => ‖W X‖) := by
    have n : ‖(1/2 : ℂ)‖ = 1/2 := by norm_num
    obtain ⟨d,h⟩ := exists_close (convex_ball ..).isPreconnected hp
      (mem_ball_self one_pos) (y := 1/2) (by rw [mem_ball, dist_zero_right, n]; norm_num)
    refine ⟨2*(Real.exp d-1), fun X => ?_⟩
    have i := h.error X
    rw [hw _ (by rw [n]; norm_num), add_sub_cancel_left, norm_mul, n] at i
    linarith
  let S := (P 0).best (fun X => ‖W X‖)
  suffices S ≤ 1 from fun X => (hb.spec.2 X).trans (mul_le_of_le_one_left
    ((P 0).mass_nonneg X) this)
  by_contra! hS
  have S0 : 0 < S := one_pos.trans hS
  have sub : closedBall (0:ℂ) (1 / S) ⊆ ball 0 1 :=
    closedBall_subset_ball (by rwa [div_lt_one S0])
  obtain ⟨d,d0,m⟩ := exists_close_uniform (convex_ball ..).isPreconnected hp
    (mem_ball_self one_pos) (isCompact_closedBall ..) sub
  let K := (Real.exp d)⁻¹
  have K0 : 0 < K := by unfold K; positivity
  have K1 : K ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_exp d0)
  obtain ⟨ε,he,e1⟩ := exists_between (show 1 - K^2 < 1 by nlinarith)
  have e0 : 0 < ε := by nlinarith
  let r := ε / S
  have r0 : 0 < r := by unfold r; positivity
  have eq : r * S = ε := div_mul_cancel₀ _ S0.ne'
  have sub' := closedBall_subset_closedBall (x := (0:ℂ))
    (show r ≤ 1/S from div_le_div_of_nonneg_right e1.le S0.le)
  have disk z (n : ‖z‖ ≤ r) : z ∈ closedBall (0:ℂ) r := by simpa using n
  have one z (hz : z ∈ closedBall (0:ℂ) r) : ‖z‖ < 1 := by simpa using sub (sub' hz)
  have err z (hz : z ∈ closedBall (0:ℂ) r) : (P 0).Error (P z).Z ε := by
    intro X
    rw [hw _ (one _ hz), add_sub_cancel_left, norm_mul, ← eq, mul_assoc]
    exact mul_le_mul (by simpa using hz) (hb.spec.2 X) (norm_nonneg _) r0.le
  have b := slope_disp (W := W) (K := K) r0.le (arc_nonneg e0.le) (arc_lt e1)
    (fun z n => propagate_arc (convex_closedBall ..).isPreconnected (hp.mono (sub'.trans sub))
      e0.le e1 err (mem_closedBall_self r0.le) (disk z n))
    (fun z n X => (inv_mul_le_iff₀ (Real.exp_pos d)).mpr ((m z (sub' (disk z n))).mass' X))
    (fun z n => hw z (one z (disk z n)))
  rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.cos_arcsin] at b
  have le : √(1-ε^2) * K ≤ 1 :=
    (mul_le_of_le_one_right (by positivity) K1).trans (by simp [sq_nonneg])
  have sle : r * S ≤ 1 - √(1-ε^2) * K := by
    rw [← le_div_iff₀' r0]
    exact best_le (div_nonneg (sub_nonneg.mpr le) r0.le) (fun X => by
      rw [div_mul_eq_mul_div, le_div_iff₀' r0]
      exact b X)
  have pos : 1 - ε < √(1-ε^2) * K := calc
    _ = √(1-ε) * √(1-ε) := (Real.mul_self_sqrt (by linarith)).symm
    _ < √(1-ε) * K := mul_lt_mul_of_pos_left ((Real.sqrt_lt' K0).mpr (by linarith))
      (Real.sqrt_pos.mpr (by linarith))
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by nlinarith only [e0,e1])) K0.le
  linarith

end OAI.NumberTheory.Langlands.Price

end

/-!
# From disk to half-plane for the affine sharp estimate

Use `t ↦ z + i 2y t/(1-t)` and clear denominators of the charge.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Price

open Metric Filter Topology Complex
open scoped Real

private def mob (z t : ℂ) : ℂ := z + I * (2*z.im) * (t / (1-t))

variable {z w t : ℂ}

private lemma slit (ht : ‖t‖ < 1) : 1-t ∈ slitPlane :=
  Or.inl (by rw [sub_re, one_re]; linarith [re_le_norm t])

private lemma ne (ht : ‖t‖ < 1) : 1-t ≠ 0 := slitPlane_ne_zero (slit ht)

private lemma mob_mem (hz : 0 < z.im) (ht : ‖t‖ < 1) : mob z t ∈ uhp := by
  have p : 0 < normSq (1-t) := normSq_pos.mpr (ne ht)
  suffices (mob z t).im * normSq (1-t) = z.im * (1 - ‖t‖^2) by
    exact pos_of_mul_pos_left (this.symm ▸ mul_pos hz
      (sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) ht (by decide)))) p.le
  rw [mob, add_im, mul_im, Complex.sq_norm]
  norm_num
  rw [div_re]
  field_simp
  simp [normSq_apply]
  ring

private lemma mob_real {r : ℝ} (hz : 0 < z.im) (hw : 0 < w.im)
    (h : z.re = w.re)
    (hr : r = (w.im-z.im)/(z.im+w.im)) : mob z r = w := by
  have e : r / (1-r) = (w.im-z.im)/(2*z.im) := by
    have r1 : 0 < 1-r := sub_pos.mpr (hr.trans_lt ((div_lt_one (by positivity)).mpr (by linarith)))
    apply (div_eq_div_iff r1.ne' (by positivity)).mpr
    linarith [(eq_div_iff (by positivity)).mp hr]
  rw [mob, ← ofReal_one, ← ofReal_sub, ← ofReal_div, e, mul_assoc,
    ← ofReal_ofNat, ← ofReal_mul, ← ofReal_mul, mul_div_cancel₀ _ (by positivity)]
  exact Complex.ext (by simp [h]) (by simp)

variable {C : TriCat.{0}}

private def clear (P : ℂ → Price C) (z t : ℂ) : Price C :=
  (P (mob z t)).scale ‖1-t‖ ((1-t).arg / π)

variable {P : ℂ → Price C}

private lemma zero : clear P z 0 = P z := by simp [clear, mob]

private lemma cont (hp : IsPolyOn P uhp 1) (hz : 0 < z.im) :
    ContinuousOn (clear P z) (ball 0 1) := by
  rintro t ht
  replace ht : ‖t‖ < 1 := by simpa using ht
  have c : ContinuousAt (mob z) t := by
    unfold mob
    have := ne ht
    fun_prop (disch := assumption)
  have cp : ContinuousAt P (mob z t) :=
    hp.choose_spec.continuousOn.continuousAt
      ((isOpen_lt continuous_const continuous_im).mem_nhds (mob_mem hz ht))
  refine ContinuousAt.continuousWithinAt (tendsto_scale (cp.comp c)
    ((continuousAt_const.sub continuousAt_id).norm)
    (((continuousAt_arg (slit ht)).comp
      (continuousAt_const.sub continuousAt_id)).div_const _)
    (norm_pos_iff.mpr (ne ht)))

private def slope (P : ℂ → Price C) (z : ℂ) (X : C) : ℂ :=
  I * (2 * z.im * deriv (fun w => (P w).Z X) z + I * (P z).Z X)

private lemma aff (hp : IsPolyOn P uhp 1) (hz : 0 < z.im) (t) (ht : ‖t‖ < 1) (X) :
    (clear P z t).Z X = (clear P z 0).Z X + t * slope P z X := by
  obtain ⟨F,h⟩ := hp
  obtain ⟨a,b,e⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one (h.deg X)
  have eq w (hw : w ∈ uhp) : (P w).Z X = a*w+b := by simp [← h.eval hw, e]
  have localEq : (fun w => (P w).Z X) =ᶠ[𝓝 z] fun w => a*w+b :=
    (continuous_im.continuousAt.eventually (lt_mem_nhds hz)).mono eq
  have n := ne ht
  rw [zero, clear, scale_Z _ (norm_pos_iff.mpr n), ray, mul_div_cancel₀ _ Real.pi_ne_zero,
    norm_mul_exp_arg_mul_I, slope, eq _ (mob_mem hz ht), eq z hz,
    localEq.deriv_eq, deriv_add_const, deriv_const_mul_id,
    mul_add I, ← mul_assoc I I, I_mul_I, mob]
  field_simp
  ring

private lemma dclear (hp : IsPolyOn P uhp 1) (hz : 0 < z.im) (ht : ‖t‖ < 1) :
    (P z).Disp (clear P z t) (Real.arcsin ‖t‖ / π) := by
  have sub := closedBall_subset_ball (x := (0:ℂ)) ht
  rw [← zero (P := P) (z := z)]
  refine propagate_arc (convex_closedBall ..).isPreconnected ((cont hp hz).mono sub)
    (norm_nonneg t) ht ?_ (mem_closedBall_self (norm_nonneg _)) (by simp)
  intro u hu X
  rw [aff hp hz u (by simpa using sub hu), add_sub_cancel_left, norm_mul]
  exact mul_le_mul (by simpa using hu)
    (linear_disk _ (cont hp hz) (aff hp hz) X) (norm_nonneg _) (norm_nonneg _)

public instance : LinearDisk where
  unit := linear_disk
  initial hp z hz X := by
    simpa [zero, slope] using linear_disk _ (cont hp hz) (aff hp hz) X
  disp hp z w hz hw h := by
    let r := (w.im-z.im)/(z.im+w.im)
    have n : ‖(r:ℂ)‖ = |z.im-w.im|/(z.im+w.im) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm z.im]
      unfold r
      rw [abs_div, abs_of_pos (add_pos hz hw)]
    have lt : ‖(r:ℂ)‖ < 1 := by
      rw [n, div_lt_one (by positivity), abs_lt]
      constructor <;> linarith
    have e : 0 ≤ 1-r := sub_nonneg.mpr ((re_le_norm (r:ℂ)).trans lt.le)
    have d := dclear hp hz lt
    rw [n, clear, mob_real hz hw h rfl, ← ofReal_one, ← ofReal_sub,
      arg_ofReal_of_nonneg e, zero_div] at d
    simpa using d.trans ((disp_scale _ _ _).symm)

end OAI.NumberTheory.Langlands.Price
