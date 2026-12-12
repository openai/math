module

public import OAI.NumberTheory.Transcendence.Schanuel.Shear.Switch
public import OAI.NumberTheory.Transcendence.Schanuel.Spectrum.Norm
import OAI.Analysis.TensorNorm
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Gram volume of a tensor power

We estimate the contribution of the log singular values to the sampled volume
using exponential moments of the log singular values of the individual shear.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Shear
open Tensor Tensor.Flat ExteriorCost PeriodRelations.Score Presentation ThermalPrice
open scoped Classical

open Spectrum Real
open scoped Matrix.Norms.L2Operator

namespace OffDiagonal

variable (r : OffDiagonal)

lemma norm_shear (c : ℂ) : ‖r.shear c‖ ≤ exp ‖c‖ := by
  unfold shear Matrix.transvection
  apply (norm_add_le ..).trans
  rw [norm_one, Matrix.l2_opNorm_single, add_comm]
  exact add_one_le_exp _

lemma det_shear (c : ℂ) : (r.shear c).det = 1 := by
  rw [shear, Matrix.det_transvection_of_ne _ _ r.ne]

lemma inverse_shear (c : ℂ) : r.shear c * r.shear (-c) = 1 := by
  rw [shear, shear, Matrix.transvection_mul_transvection_same _ _ r.ne,
    add_neg_cancel, Matrix.transvection_zero]

def singleSVD (c : ℂ) : LogSVD (r.shear c) :=
  LogSVD.choose _ (Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
    ⟨_, r.inverse_shear c⟩)

lemma pitch_le (c : ℂ) (x : PairIndex) : |(r.singleSVD c).pitch x| ≤ ‖c‖ :=
  (r.singleSVD c).abs_pitch_le (r.norm_shear c) (r.inverse_shear c)
    (by simpa only [norm_neg] using r.norm_shear (-c)) x

lemma sum_pitch (c : ℂ) : ∑ x, (r.singleSVD c).pitch x = 0 := by
  rw [← (r.singleSVD c).log_det, det_shear, norm_one, log_one]

lemma mgf_singleSVD {c : ℂ} {u : ℝ} (hu : 0 ≤ u) (h : u * ‖c‖ ≤ 1) :
    ∑ x, exp (u * (r.singleSVD c).pitch x) ≤ 8 * exp ((u * ‖c‖)^2) := by
  calc
    _ ≤ ∑ x, (exp ((u * ‖c‖)^2) + u * (r.singleSVD c).pitch x) := by
      refine Finset.sum_le_sum fun x _ => ?_
      have hx : |u * (r.singleSVD c).pitch x| ≤ u * ‖c‖ := by
        rw [abs_mul, abs_of_nonneg hu]
        exact mul_le_mul_of_nonneg_left (r.pitch_le c x) hu
      have hs : (u * (r.singleSVD c).pitch x)^2 ≤ (u * ‖c‖)^2 := by
        rw [← sq_abs]; gcongr
      linarith [le_of_abs_le (abs_exp_sub_one_sub_id_le (hx.trans h)),
        add_one_le_exp ((u * ‖c‖)^2)]
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, r.sum_pitch]
      norm_num

lemma tensorMatrix_keys (n : ℕ) (f : PairIndex → ℝ) :
    tensorMatrix n (keys f) = keys (fun x => ∑ i, f (wordEquiv n x i)) := by
  simp only [keys, tensorMatrix_diag, exp_sum, Complex.ofReal_prod]

def tensorSVD (n : ℕ) (c : ℂ) : LogSVD (r.wave n c) where
  pitch x := ∑ i, (r.singleSVD c).pitch (wordEquiv n x i)
  left := tensorMatrix n (r.singleSVD c).left
  right := tensorMatrix n (r.singleSVD c).right
  left_mul := by
    rw [← tensorMatrix_conjTranspose, ← tensorMatrix_mul, (r.singleSVD c).left_mul, tensorMatrix_one]
  right_mul := by
    rw [← tensorMatrix_conjTranspose, ← tensorMatrix_mul, (r.singleSVD c).right_mul, tensorMatrix_one]
  eq_mul := by
    rw [← tensorMatrix_keys, ← tensorMatrix_mul, ← tensorMatrix_mul, ← (r.singleSVD c).eq_mul]; rfl

lemma mgf_tensorSVD (n : ℕ) {c : ℂ} {u : ℝ} (hu : 0 ≤ u) (h : u * ‖c‖ ≤ 1) :
    ∑ x, exp (u * (r.tensorSVD n c).pitch x) ≤
      Fintype.card (PairWord n) * exp (n * (u * ‖c‖)^2) := by
  simp only [tensorSVD, Finset.mul_sum, exp_sum]
  rw [sum_sea (fun (_ : Fin n) x => exp (u * (r.singleSVD c).pitch x)),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, card_sea, Nat.cast_pow,
    Nat.cast_ofNat, exp_nat_mul, ← mul_pow]
  exact pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => (exp_pos _).le)) (r.mgf_singleSVD hu h) _

end OffDiagonal

private lemma soft_le (x : ℝ) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) :
    q * log (1 + exp x) ≤ exp (x*q) := by
  have h := add_one_le_exp (log (1 + exp x) * q)
  rw [← rpow_def_of_pos (by positivity)] at h
  have h' := h.trans (Real.rpow_add_le_add_rpow zero_le_one (exp_pos x).le hq hq')
  rw [Real.one_rpow, Real.rpow_def_of_pos (exp_pos x), log_exp] at h'
  linarith

namespace Tune

variable (r : Tune)

/-- Square-root coupling. -/
def echo := exp (-(r.a*r.k)/2)

/-- Half strike exponent. -/
def decayExponent := -r.s/(2*r.t)

lemma tensorSVD_tail (p : ℝ) :
    r.t * (log (1 + exp (2 * (p+r.decayExponent))) / 2) ≤
      r.tail * exp (r.t/r.h * p) := by
  have ht := r.good.t_pos
  have hh := r.h_pos
  have hs := r.strike
  have hq : r.t/(2*r.h) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact r.good.t_le_span.trans (by change r.h ≤ _; linarith)
  calc
    _ = r.h * (r.t/(2*r.h) * log (1 + exp (2 * (p+r.decayExponent)))) := by field_simp
    _ ≤ r.h * exp (2 * (p+r.decayExponent) * (r.t/(2*r.h))) :=
      mul_le_mul_of_nonneg_left (soft_le _ (by positivity) hq) hh.le
    _ = r.h * exp (-r.s / (2*r.h) + r.t/r.h * p) := by
      congr 2
      unfold decayExponent
      field_simp
      ring
    _ ≤ _ := by
      rw [tail, mul_assoc, ← exp_add, neg_div, neg_div]
      gcongr
      norm_num

lemma tensorSVD_moment (c : ℂ) (hc : ‖c‖ ≤ r.echo) :
    ∑ x, exp (r.t/r.h * (r.tensorSVD r.n c).pitch x) ≤ Fintype.card (PairWord r.n) * 3 := by
  have ht := r.good.t_pos
  have hh := r.h_pos
  have he : r.echo ≤ 1 := exp_le_one_iff.mpr <| by
    have := mul_nonneg r.good.a_nn r.good.k_pos.le
    linarith
  have hu : r.t/r.h ≤ 1 := (div_le_one hh).mpr r.good.t_le_span
  apply (r.mgf_tensorSVD r.n (by positivity)
    ((mul_le_of_le_one_left (norm_nonneg _) hu).trans (hc.trans he))).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply le_trans _ Real.exp_one_lt_three.le
  apply exp_le_exp.mpr
  rw [div_mul_eq_mul_div, div_pow, ← mul_div_assoc, div_le_one (by positivity)]
  apply le_trans _ r.good.variance
  change _ ≤ r.n * (r.t * r.echo)^2
  gcongr

lemma surcharge (c : ℂ) (hc : ‖c‖ ≤ r.echo) :
    r.t * Spectrum.depth (r.shearPacket c (exp r.decayExponent)).mat / Fintype.card (PairWord r.n) ≤ 3*r.tail := by
  rw [div_le_iff₀ (by positivity),
    depth_switch (N := (r.shearPacket c (exp r.decayExponent)).mat) ((r.tensorSVD r.n c).tune r.decayExponent) (gram_switch _), Finset.mul_sum]
  apply le_trans (Finset.sum_le_sum fun x _ => r.tensorSVD_tail ((r.tensorSVD r.n c).pitch x))
  rw [← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left (r.tensorSVD_moment c hc) r.tail_pos.le).trans
  exact le_of_eq (by ring)

lemma echo_pos : 0 < r.echo := exp_pos _

lemma echo_sq : r.echo * r.echo = exp (-r.a*r.k) := by
  rw [echo, ← exp_add, add_halves, neg_mul]

lemma spray_shear (c : ℂ) (x y : PairIndex) :
    r.shear (r.echo * c) x y = r.shear c x y * ↑(exp (r.feeze (x,y)/r.t)) := by
  rw [r.shear_apply, r.shear_apply, add_mul]
  congr 1
  · split
    · next h => subst y; simp [feeze]
    · simp
  · split
    · next h =>
        rcases h with ⟨rfl,rfl⟩
        have e : r.feeze ((r.p,r.i),r.q,r.j)/r.t = -(r.a*r.k)/2 := by
          simp only [feeze, hit, ↓reduceIte, ite_eq_right r.apart.symm, add_zero]
          have := r.good.t_pos
          field_simp
        rw [e, echo, mul_comm]
    · simp

lemma spray_wave (c : ℂ) (x y : PairWord r.n) :
    r.wave r.n (r.echo * c) x y = r.wave r.n c x y * ↑(exp (r.spray (x,y)/r.t)) := by
  simp only [OffDiagonal.wave, tensorMatrix, Matrix.of_apply, spray_shear, Finset.prod_mul_distrib,
    spray_sum, Finset.sum_div, exp_sum, Complex.ofReal_prod]

lemma weightSum_shearPacket (c : ℂ) (x y : PairWord r.n) (b : Bool) :
    (r.shearPacket (r.echo * c) (exp (-r.s/r.t))).mat x (y,b) =
      (r.shearPacket c (exp r.decayExponent)).mat x (y,b) * ↑(exp (r.weightSum (x,y,b)/r.t)) := by
  rw [weightSum_apply]
  simp only [shearPacket, packet, switch, Matrix.of_apply]
  split
  · next hb =>
    subst b
    simp only [Matrix.smul_apply, smul_eq_mul, spray_wave, tag, ↓reduceIte]
    have h : exp (-r.s/r.t) = exp r.decayExponent * exp r.decayExponent := by
      rw [← exp_add, decayExponent]
      congr 1; ring
    rw [add_div, exp_add, h, div_div, ← decayExponent]
    push_cast
    ring
  · next hb =>
    split
    · next h =>
      subst y
      simp [spray,tag,hb]
    · simp

lemma half_coupling (c : ℂ) (hc : ‖c‖ ≤ exp (-r.a*r.k)) :
    ∃ d : ℂ, ‖d‖ ≤ r.echo ∧ c = r.echo * d := by
  refine ⟨c / r.echo, ?_, ?_⟩
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg r.echo_pos.le,
      div_le_iff₀ r.echo_pos, echo_sq]
    exact hc
  · have h : (r.echo : ℂ) ≠ 0 := by exact_mod_cast r.echo_pos.ne'
    field_simp

lemma map_shearPacket {F : Type*} [FunLike F ℂ ℂ] [RingHomClass F ℂ ℂ]
    (σ : F) (c z : ℂ) (x y : PairWord r.n) (b : Bool) :
    σ ((r.shearPacket c z).mat x (y,b)) = (r.shearPacket (σ c) (σ z)).mat x (y,b) := by
  simp [shearPacket, packet, switch, OffDiagonal.wave, tensorMatrix, OffDiagonal.shear_apply, apply_ite σ]

end Tune

end OAI.NumberTheory.Transcendence.Schanuel.Shear
