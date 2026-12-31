module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Matching.Price
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.AuxPath

/-!
# Calibration determinant and mean
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open Matrix
variable (M : ModeAlg)

namespace ModeAlg

variable {ι : Type} [Fintype ι] {a b c : ℝ}
local notation "I" => M.eye ι
local notation "X" => M.attach (a • I) (b • I) (c • I)

lemma schur_scalar (hc : c ≠ 0) :
    M.schur (a • I) (b • I) (c • I) = ((a*c - b^2) / c) • I := by
  rw [schur, M.pd_eye.inv_smul hc, M.inv_eye]
  simp only [conjTranspose_smul, star_trivial, M.conjTranspose_eye, Matrix.smul_mul,
    Matrix.mul_smul, M.eye_mul, smul_smul, ← sub_smul]
  congr 1
  field_simp

lemma pd_attach_scalar (hc : 0 < c) (hd : 0 < a*c - b^2) : M.PD X := by
  rw [M.pd_attach_iff (M.pd_eye.smul hc), M.schur_scalar hc.ne']
  exact M.pd_eye.smul (div_pos hd hc)

lemma det_attach_scalar (hc : 0 < c) (hd : 0 < a*c - b^2) :
    M.det X = (a*c - b^2) ^ (M.a * Fintype.card ι) := by
  rw [(M.pd_attach_scalar hc hd).det_attach, M.schur_scalar hc.ne',
    M.det_scalar _ hc.le, M.det_scalar _ (div_pos hd hc).le,
    ← Real.mul_rpow hc.le (div_pos hd hc).le, mul_div_cancel₀ _ hc.ne']

lemma inv_attach_scalar (hc : 0 < c) (hd : 0 < a*c - b^2) :
    M.inv X = (a*c - b^2)⁻¹ • M.attach (c • I) ((-b) • I) (a • I) := by
  let Y := M.attach (c • I) ((-b) • I) (a • I)
  have he : X * Y = (a*c - b^2) • M.eye _ := by
    unfold Y
    rw [M.eye_attach, ← M.attach_smul, smul_zero]
    unfold attach
    rw [fromBlocks_multiply]
    simp only [conjTranspose_smul, star_trivial, M.conjTranspose_eye, Matrix.smul_mul,
      Matrix.mul_smul, M.eye_mul, conjTranspose_zero]
    congr 1 <;> module
  rw [← inv_smul_smul₀ hd.ne' (M.inv X), ← M.mul_eye (M.inv X), ← Matrix.mul_smul,
    ← he, ← Matrix.mul_assoc, (M.pd_attach_scalar hc hd).inv_mul_eye, M.eye_mul]

end ModeAlg

namespace Matching

variable {w w' : Ctx Noise} (x y : Noise)

lemma det_sqr_pos : 0 < x.val * y.val - (1/2)^2 := by
  nlinarith [x.property.1, y.property.1]

lemma det_one_pair :
    M.det ((pair x y).one M (center M _)) = det x y ^ M.a := by
  rw [one_pair, M.det_attach_scalar (by linarith [y.property.1]) (det_sqr_pos ..)]
  norm_num [det]

lemma det_passive_pair :
    M.det ((pair x y).passive M) = (4/3 : ℝ) ^ M.a := by
  rw [passive_pair, M.det_attach_scalar (by norm_num) (by norm_num)]
  norm_num

lemma det_two_pair :
    M.det ((pair x y).two M (center M _)) = (4/3 : ℝ) ^ M.a * det x y ^ M.a := by
  rw [det_two (pd_one_center ..), det_passive_pair, det_one_pair]

lemma det_passive (m : Matching w) :
    M.det (m.passive M) = (4/3 : ℝ) ^ (M.a / 2 * Fintype.card w.pos) := by
  induction m with
  | unit =>
    change M.det (ι := Empty) _ = (4/3 : ℝ) ^ (M.a / 2 * Fintype.card Empty)
    simp [Subsingleton.elim (passive M unit) (M.eye Empty)]
  | pair x y =>
    change _ = (4/3 : ℝ) ^ (M.a / 2 * Fintype.card (Unit ⊕ Unit))
    rw [det_passive_pair]
    congr 1
    simp
  | @join w w' l r hl hr =>
    change _ = (4/3 : ℝ) ^ (M.a / 2 * Fintype.card (w.pos ⊕ w'.pos))
    rw [passive_join, (l.pd_passive M).det_attach_zero (r.pd_passive M), hl, hr,
      Fintype.card_sum, Nat.cast_add, mul_add, Real.rpow_add (by norm_num)]
  | reindex _ e h =>
    rw [passive_reindex, M.det_submatrix_equiv, h, Fintype.card_congr e.equiv]

/-- At the central point, the inverse active block exactly recovers the mean. -/
lemma mean_center (m : Matching w) :
    m.mean M = (-M.a) • M.inv (m.one M (center M _)) := by
  induction m with
  | unit =>
    exact Matrix.ext fun (i : Empty) => i.elim
  | pair x y =>
    rw [one_pair, M.inv_attach_scalar (by linarith [y.property.1]) (det_sqr_pos ..), smul_smul]
    change pairMean M x y = _
    simp [pairMean, det, ModeAlg.attach, M.eye_eq, div_eq_mul_inv,
      show ((2:ℝ)⁻¹)^2 = (4:ℝ)⁻¹ by norm_num]
  | join l r hl hr =>
    rw [center_pair, one_join, (l.pd_one_center M).inv_attach_zero (r.pd_one_center M),
      ← M.attach_smul, ← hl, ← hr, smul_zero, ModeAlg.attach, conjTranspose_zero]
    rfl
  | @reindex w w' m e h =>
    change (m.mean M).submatrix e.equiv.symm e.equiv.symm = _
    have he : (center M w).submatrix e.equiv.symm e.equiv.symm = center M w' :=
      center_submatrix M w w' e.symm.emb
    rw [← he, one_reindex, M.inv_submatrix_equiv, h]
    rfl

end Matching
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
