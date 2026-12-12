module

public import OAI.NumberTheory.Transcendence.Exponential.Siegel.Family
import OAI.NumberTheory.Transcendence.Exponential.Siegel.ThetaBasic
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

/-!
# A partial inversion and its theta multiplier

Split off the sum over one coordinate; after including the fiber
quadratic factor, the transformation becomes a direct application
of the scalar Jacobi theta identity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Siegel

open Matrix
open scoped Matrix.Norms.Elementwise

open Complex (I)

variable {g : ℕ} {τ : Mat g} (i : Fin g)

namespace Gamma

local notation "e" => single i i 1

def flip : Gamma g :=
  ⟨fromBlocks (1-e) e (-e) (1-e), SymplecticGroup.fromBlocks_mem_iff.mpr (by
    simp [Matrix.sub_mul, Matrix.mul_sub, single_mul_single_same])⟩

lemma flip_mx : (flip i).mx ℂ = fromBlocks (1-e) e (-e) (1-e) := by
  have h : ix ℂ e = e := by ext; simp [ix_apply, single_apply]
  simp [flip, mx, ix_fromBlocks, ix_sub, ix_neg, h]

lemma denom_flip (τ : Mat g) : (flip i).denom τ = τ * e + (1-e) := by
  simp [denom, W, flip_mx, fromCols_mul_fromBlocks]

lemma denom_flip_update (τ : Mat g) :
    (flip i).denom τ = updateCol 1 i (τ.col i) := by
  rw [denom_flip]
  ext j k
  by_cases h : k = i
  · subst k
    simp [mul_apply, single_apply, one_apply, eq_comm]
  · simp [mul_apply, Ne.symm h, h]

lemma det_denom_flip (τ : Mat g) : ((flip i).denom τ).det = τ i i := by
  rw [denom_flip_update, ← cramer_apply, cramer_one]; rfl

lemma ht_flip (h : IsSiegel τ) :
    ht τ = ‖τ i i‖ ^ 2 * ht ((flip i).act τ) := by rw [← det_denom_flip i τ, ← ht_act _ h]

lemma diag_ne (h : IsSiegel τ) : τ i i ≠ 0 := by
  rw [← det_denom_flip i τ]
  exact ((isUnit_iff_isUnit_det _).mp ((flip i).denom_unit h)).ne_zero

lemma flip_vec (w : Vect g) :
    (flip i).mx ℂ *ᵥ w =
      Sum.elim (fstV w - e *ᵥ fstV w + e *ᵥ sndV w)
        (-(e *ᵥ fstV w) + (sndV w - e *ᵥ sndV w)) := by
  simp [flip_mx, fromBlocks_mulVec, neg_mulVec, sub_mulVec, fstV, sndV]

private lemma e_vec (v : Fin g → ℂ) : e *ᵥ v = Pi.single i (v i) := by
  rw [single_mulVec, one_mul]; rfl

lemma flip_z (h : IsSiegel τ) (w : Vect g) :
    (W τ *ᵥ ((flip i).mx ℂ *ᵥ w)) i / τ i i = (W ((flip i).act τ) *ᵥ w) i := by
  rw [div_eq_iff (diag_ne i h), mulVec_mulVec, W_act _ h, ← mulVec_mulVec]
  generalize W _ *ᵥ w = v
  rw [denom_flip, add_mulVec, sub_mulVec, ← mulVec_mulVec, e_vec]
  simp [mulVec_single, mul_comm]

lemma flip_diag (h : IsSiegel τ) : (flip i).act τ i i = -1 / τ i i := by
  have hz := flip_z i h (Sum.elim (Pi.single i 1) 0)
  simp only [W_mulVec, flip_vec, e_vec, fstV_elim, sndV_elim] at hz
  simpa using hz.symm

lemma flip_fixed {x : Fin g → ℂ} (hx : x i = 0) :
    (flip i).mx ℂ *ᵥ Sum.elim x 0 = Sum.elim x 0 := by simp [flip_vec, e_vec, hx]

private lemma flip_fst (h : IsSiegel τ) (w : Vect g) :
    let v := (flip i).mx ℂ *ᵥ w
    ((flip i).denom τ)ᵀ *ᵥ fstV v = fstV w + Pi.single i ((W τ *ᵥ v) i) := by
  intro v
  rw [denom_flip, W_mulVec, Pi.add_apply]
  simp only [transpose_add, transpose_sub, transpose_one, transpose_mul, transpose_single,
    h.1.eq, add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, e_vec]
  ext j
  by_cases hj : j = i
  · subst j
    simp
    have : sndV v i = -(fstV w i) := by simp [v, flip_vec, e_vec]
    change v (.inr i) = -(w (.inl i)) at this
    rw [this]
    abel
  · simp [hj, v, flip_vec, e_vec]

lemma flip_quad (h : IsSiegel τ) (w : Vect g) :
    thetaQuad τ ((flip i).mx ℂ *ᵥ w) =
      thetaQuad ((flip i).act τ) w + (W τ *ᵥ ((flip i).mx ℂ *ᵥ w)) i ^ 2 / τ i i := by
  rw [sq, mul_div_assoc, flip_z i h]
  unfold thetaQuad
  conv_lhs =>
    rw [mulVec_mulVec, W_act _ h, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  rw [flip_fst i h w, add_dotProduct, single_dotProduct]

end Gamma

namespace Inversion

private def glue : {n : Fin g → ℤ // n i = 0} × ℤ ≃ (Fin g → ℤ) where
  toFun p := Pi.single i p.2 + p.1.val
  invFun n := (⟨n - Pi.single i (n i), by simp⟩, n i)
  left_inv := by
    rintro ⟨⟨n,h⟩,z⟩
    simp [h]
  right_inv := by intro n; simp

private lemma θexp_single (τ : Mat g) (z) (k : ℤ) :
    θexp τ z (Pi.single i k) = jacobiTheta₂_term k (z i) (τ i i) := by
  simp [θexp, single_dotProduct, mulVec_single, jacobiTheta₂_term]
  congr 1; ring

private lemma theta_split (h : IsSiegel τ) (z) :
    θ 0 0 τ z = ∑' n : {n : Fin g → ℤ // n i = 0},
      θexp τ z (iv ℂ n.val) * jacobiTheta₂ ((z + τ *ᵥ iv ℂ n.val) i) (τ i i) := by
  have hs := ((glue i).summable_iff.mpr (h.summable 0 0 z)).tsum_prod
  rw [θ, ← (glue i).tsum_eq, ← Function.comp_def, hs]
  refine tsum_congr fun n => ?_
  rw [jacobiTheta₂, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [Function.comp_apply, θterm, add_zero, add_zero]
  rw [show (fun j => ((glue i (n,k)) j : ℂ)) = iv ℂ (Pi.single i k + n.val) from rfl]
  rw [iv_add, iv_single, θexp_add h.1, θexp_single]

private lemma term_quad (h : IsSiegel τ) (w : Vect g) (x) :
    expi (thetaQuad τ w) * θexp τ (W τ *ᵥ w) x =
      expi (w ⬝ᵥ J (Fin g) ℂ *ᵥ Sum.elim x 0) * expi (thetaQuad τ (w + Sum.elim x 0)) := by
  have hs := quad_transpose τ (fstV w) x
  rw [h.1.eq] at hs
  unfold expi θexp
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [thetaQuad, pair_blocks, fstV_add, mulVec_add, W_mulVec, fstV_elim, sndV_elim,
    add_zero, dotProduct_zero, dotProduct_add, add_dotProduct, hs, dotProduct_comm (sndV w)]
  ring

private def core (τ : Mat g) (w : Vect g) : ℂ :=
  expi (thetaQuad τ w) * jacobiTheta₂ ((W τ *ᵥ w) i) (τ i i)

private lemma thetaF_split (h : IsSiegel τ) (w : Vect g) :
    thetaF 0 τ w = ∑' n : {n : Fin g → ℤ // n i = 0},
      expi (w ⬝ᵥ J (Fin g) ℂ *ᵥ Sum.elim (iv ℂ n.val) 0) *
        core i τ (w + Sum.elim (iv ℂ n.val) 0) := by
  rw [thetaF, fstV_zero, sndV_zero, theta_split i h, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [core, ← mul_assoc, term_quad h, mul_assoc, mulVec_add, W_mulVec _ (Sum.elim _ _),
    fstV_elim, sndV_elim, add_zero]

private def factor (t : ℂ) : ℂ := 1 / (-I * t) ^ (1/2 : ℂ)

private lemma jacobi_flip (z t q : ℂ) :
    expi (q + z ^ 2 / t) * jacobiTheta₂ z t =
      factor t * (expi q * jacobiTheta₂ (z/t) (-1/t)) := by
  rw [jacobiTheta₂_functional_equation, ← mul_assoc, mul_left_comm]
  unfold expi factor
  rw [← Complex.exp_add, ← mul_assoc]
  ring_nf

private lemma core_flip (h : IsSiegel τ) (w : Vect g) :
    core i τ ((Gamma.flip i).mx ℂ *ᵥ w) =
      factor (τ i i) * core i ((Gamma.flip i).act τ) w := by
  unfold core
  rw [Gamma.flip_quad i h, jacobi_flip, Gamma.flip_z i h, Gamma.flip_diag i h]

private lemma thetaF_flip (h : IsSiegel τ) (w : Vect g) :
    thetaF 0 τ ((Gamma.flip i).mx ℂ *ᵥ w) =
      factor (τ i i) * thetaF 0 ((Gamma.flip i).act τ) w := by
  rw [thetaF_split i h, thetaF_split i ((Gamma.flip i).siegel h), ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have he := Gamma.flip_fixed i (x := iv ℂ n.val) (by simp [iv, n.property])
  conv_lhs => rw [← he]
  rw [Gamma.pair_mx, ← mulVec_add, core_flip i h, mul_left_comm]

private lemma norm_factor (t : ℂ) : ‖factor t‖ ^ 4 = (‖t‖ ^ 2)⁻¹ := by
  rw [show 4 = 2*2 by rfl, pow_mul, ← norm_pow, factor, one_div, inv_pow, ← Complex.cpow_mul_nat]
  norm_num [inv_pow]

end Inversion

open Inversion in
lemma Good.flip (h : IsSiegel τ) : Good τ (Gamma.flip i) := by
  intro N _
  refine ⟨_, transform_of_zero h ?_ Level.zero (thetaF_flip i h)⟩
  rw [norm_factor, Gamma.ht_flip i h, inv_mul_cancel_left₀]
  exact pow_ne_zero _ (norm_ne_zero_iff.mpr (Gamma.diag_ne i h))

end OAI.NumberTheory.Transcendence.Exponential.Siegel
