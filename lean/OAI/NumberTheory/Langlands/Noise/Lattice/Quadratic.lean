module

public import OAI.Probability.Langlands.Cov.Size

/-!
# Quadratic penalty in active coordinates

Squared norm in covariance coordinates, scaled by exp(-2t).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Noise.Lattice

open Probability.Langlands

open Real (exp)

open Cov
open scoped _root_.Matrix _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

variable {ι κ : Type} [Fintype ι] [Fintype κ] (Q : Point ι)

open Classical in
def penalty (t : ℝ) (x : ι → ℂ) : ℝ :=
  Real.exp (-2*t) * (star x ⬝ᵥ (Q⁻¹.val *ᵥ x)).re

variable (t : ℝ) (x : ι → ℂ)

lemma penalty_eq [h : DecidableEq ι] :
    penalty Q t x = Real.exp (-2*t) * (star x ⬝ᵥ (Q⁻¹.val *ᵥ x)).re := by
  obtain rfl := Subsingleton.elim h (Classical.typeDecidableEq _)
  rfl

lemma continuous_penalty (x : ι → ℂ) :
    Continuous (fun z : Point ι × ℝ ↦ penalty z.1 z.2 x) := by
  classical
  have : ContinuousInv (Point ι) :=
    ⟨Point.isEmbedding_val.continuous_iff.mpr <| continuous_iff_continuousAt.mpr fun Q ↦
      (continuousAt_matrix_inv Q.val (by
        rw [Ring.inverse_eq_inv']
        exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det _).mp Q.isUnit).ne_zero)).comp
          Point.continuous_val.continuousAt⟩
  simp only [penalty_eq]
  refine Continuous.mul (by fun_prop) (Complex.continuous_re.comp
    (continuous_const.dotProduct (Continuous.matrix_mulVec ?_ continuous_const)))
  exact Point.continuous_val.comp continuous_fst.inv

@[simp] lemma penalty_zero : penalty Q t 0 = 0 := by simp [penalty]

lemma penalty_neg : penalty Q t (-x) = penalty Q t x := by simp [penalty, Matrix.mulVec_neg]

lemma penalty_reindex (e : ι ≃ κ) :
    penalty (Q.reindex e) t (x ∘ e.symm) = penalty Q t x := by
  classical
  rw [penalty_eq, penalty_eq, Point.val_inv, Point.val_reindex, Matrix.inv_reindex,
    Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv,
    show ((x ∘ e.symm) ∘ e.symm.symm) = x by ext; simp]
  apply congrArg (fun w : ℂ ↦ Real.exp (-2*t) * w.re)
  exact e.symm.sum_comp (fun i ↦ star (x i) * (Q⁻¹.val *ᵥ x) i)

lemma penalty_scale (s : ℝ) :
    penalty (scale s Q) t x = penalty Q (t+s) x := by
  classical
  rw [penalty_eq, inv_scale, val_scale, Matrix.smul_mulVec, dotProduct_smul,
    Complex.smul_re, smul_eq_mul, ← mul_assoc, ← Real.exp_add, penalty_eq]
  congr 2
  ring

lemma penalty_prod (R : Point κ) (y : ι ⊕ κ → ℂ) :
    penalty (Q.prod R) t y =
      penalty Q t (y ∘ Sum.inl) + penalty R t (y ∘ Sum.inr) := by
  classical
  rw [penalty_eq, penalty_eq, penalty_eq, Cov.inv_prod, Point.val_prod, Matrix.fromBlocks_mulVec]
  simp [dotProduct, Fintype.sum_sum_type, mul_add]

variable [DecidableEq ι]

lemma penalty_smul (F : Frame ι) :
    penalty (F • Q) t ((F : Matrix ι ι ℂ) *ᵥ x) = penalty Q t x := by
  rw [penalty_eq, penalty_eq, inv_smul_point, Point.val_smul, coe_dual,
      Matrix.conjTranspose_conjTranspose, ← Matrix.GeneralLinearGroup.coe_inv,
      Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.conjTranspose_mul,
    Units.inv_mul, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_assoc,
    Units.inv_mul, Matrix.mul_one]

def white : ι → ℂ := ((Q.frame⁻¹ : Frame ι) : Matrix ι ι ℂ) *ᵥ x

lemma white_add (y : ι → ℂ) : white Q (x+y) = white Q x + white Q y :=
  Matrix.mulVec_add ..

lemma frame_white : (Q.frame : Matrix ι ι ℂ) *ᵥ white Q x = x := by
  rw [white, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]

lemma penalty_sum :
    penalty Q t x = ∑ i, (‖white Q x i‖ / Real.exp t)^2 := by
  calc
    _ = penalty (Q.frame⁻¹ • Q) t (white Q x) := (penalty_smul ..).symm
    _ = _ := by
      rw [Point.inv_frame_smul, penalty_eq, inv_one_point, Point.val_one, Matrix.one_mulVec,
        dotProduct, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Pi.star_apply, Complex.star_def, mul_comm ((starRingEnd ℂ) _), Complex.mul_conj,
        Complex.ofReal_re,
        Complex.normSq_eq_norm_sq, neg_mul, Real.exp_neg, two_mul, Real.exp_add, div_pow,
        sq (Real.exp t)]
      ring

omit [DecidableEq ι] in
lemma penalty_nonneg : 0 ≤ penalty Q t x := by
  classical
  rw [penalty_sum]
  positivity

variable {Q t x}

lemma mulVec_entry_le {M : Matrix ι ι ℂ} {a b : ℝ}
    (hM : ‖M‖ ≤ a) (hx : ∀ i, ‖x i‖ ≤ b) (j) :
    ‖(M *ᵥ x) j‖ ≤ Fintype.card ι * (a * b) :=
  (norm_sum_le ..).trans (by
    have h : ∀ i, ‖M j i * x i‖ ≤ a*b := fun i ↦
      (norm_mul_le ..).trans <| mul_le_mul ((entry_le ..).trans hM) (hx i)
        (norm_nonneg _) ((norm_nonneg _).trans hM)
    simpa using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ h i))

variable {a b u r : ℝ}

lemma white_le (h : penalty Q t x ≤ a) (ha : 1 ≤ a) (i) :
    ‖white Q x i‖ / Real.exp t ≤ a := by
  rw [penalty_sum] at h
  have hs : (‖white Q x i‖ / Real.exp t)^2 ≤ a := le_trans
    (Finset.single_le_sum (f := fun j ↦ (‖white Q x j‖ / Real.exp t)^2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)) h
  nlinarith

lemma active_le (hQ : SmallPt r Q) (h : penalty Q t x ≤ a) (ha : 1 ≤ a) (i) :
    ‖x i‖ ≤ Fintype.card ι * (r * (a * Real.exp t)) := by
  rw [← frame_white Q x]
  exact mulVec_entry_le hQ.frame.norm_le
    (fun j ↦ (div_le_iff₀ (Real.exp_pos _)).mp (white_le h ha j)) i

lemma penalty_error (hQ : SmallPt r Q) (h : penalty Q t x ≤ a) (ha : 1 ≤ a)
    {y : ι → ℂ} (he : ∀ i, ‖y i - x i‖ ≤ b)
    (hu : Fintype.card ι * (r * b) / Real.exp t ≤ u) :
    penalty Q t y ≤ penalty Q t x + Fintype.card ι * (2*a*u + u^2) := by
  have hi (i) : (‖white Q y i‖ / Real.exp t)^2 ≤
      (‖white Q x i‖ / Real.exp t)^2 + (2*a*u + u^2) := by
    have hd : ‖white Q (y-x) i‖ / Real.exp t ≤ u :=
      le_trans (div_le_div_of_nonneg_right
        (mulVec_entry_le hQ.frame.inv_le (x := y-x) he i) (Real.exp_pos _).le) hu
    have hu0 : 0 ≤ u := le_trans (by positivity) hd
    have hle : ‖white Q y i‖ / Real.exp t ≤ ‖white Q x i‖ / Real.exp t + u := by
      conv_lhs => rw [show y = x + (y-x) by abel]
      rw [white_add, Pi.add_apply]
      exact (div_le_div_of_nonneg_right (norm_add_le ..) (Real.exp_pos _).le).trans
        (by rw [add_div]; gcongr)
    refine (pow_le_pow_left₀ (by positivity) hle _).trans ?_
    rw [add_sq, add_assoc]
    gcongr
    exact white_le h ha i
  rw [penalty_sum, penalty_sum]
  simpa [Finset.sum_add_distrib, mul_add] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hi i)

lemma matrix_le {M : Matrix ι ι ℂ} (ha : 0 ≤ a)
    (h : ∀ i j, ‖(M - 1) i j‖ ≤ a) : ‖M‖ ≤ Fintype.card ι * (a+1) := by
  have hi (i j) : ‖M i j‖ ≤ a+1 :=
    (norm_le_norm_sub_add _ ((1 : Matrix ι ι ℂ) i j)).trans
      (add_le_add (h i j) (by rw [Matrix.one_apply]; split <;> simp))
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [Matrix.frobenius_norm_sq]
  calc
    _ ≤ ∑ _i : ι, ∑ _j : ι, (a+1)^2 := by gcongr; exact hi ..
    _ = _ := by rw [mul_pow]; simp [sq, mul_assoc]

end OAI.NumberTheory.Langlands.Noise.Lattice
