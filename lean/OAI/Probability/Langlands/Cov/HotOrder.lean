module

public import OAI.Probability.Langlands.Cov.Hot
public import OAI.Probability.Langlands.Cov.Order

/-!
# Heating preserves order

In particular heating towards the same row space from two different
base points gives rays at bounded distance. Likewise cooling.
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.Cov

open scoped Matrix MatrixOrder ComplexOrder

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Marginal covariance on arbitrary independent rows. -/
def marginal (Q : Point ι) (A : Matrix κ ι ℂ) (ha : A.rank = Fintype.card κ) : Point κ :=
  ⟨_, Q.posDef.mul_mul_conjTranspose_same (rank_iff_vecMul_injective.mp ha)⟩

variable (A : Matrix κ ι ℂ)

@[simp] theorem val_marginal (Q : Point ι) (ha : A.rank = Fintype.card κ) :
    (marginal Q A ha).val = A * Q.val * Aᴴ := rfl

private theorem preserve {P Q : Point ι} (h : P ≤ Q) :
    A * P.val * Aᴴ ≤ A * Q.val * Aᴴ := by
  rw [Matrix.le_iff, ← Matrix.sub_mul, ← Matrix.mul_sub]
  exact (le_iff.mp h).mul_mul_conjTranspose_same _

theorem marginal_mono (ha : A.rank = Fintype.card κ) {P Q : Point ι} (h : P ≤ Q) :
    marginal P A ha ≤ marginal Q A ha :=
  preserve A h

theorem marginal_scale (ha : A.rank = Fintype.card κ) (s : ℝ) (Q : Point ι) :
    marginal (scale s Q) A ha = scale s (marginal Q A ha) :=
  Point.ext (by simp)

variable [DecidableEq ι]

private theorem formula [DecidableEq κ] (Q : Point ι) (ha : A.rank = Fintype.card κ) (t : ℝ) :
    (hot Q A t)⁻¹.val =
      Q⁻¹.val + (Real.exp (2*t) - 1) • (Aᴴ * (marginal Q A ha)⁻¹.val * A) :=
  hot_formula Q A ha t

theorem hot_scale (Q : Point ι) (s t : ℝ) :
    hot (scale s Q) A t = scale s (hot Q A t) := by
  obtain ⟨B,h⟩ := exists_sameRows A
  have hr : B.rank = Fintype.card (Fin A.rank) := by rw [Fintype.card_fin, ← h.rank_eq]
  apply inv_injective
  apply Point.ext
  rw [h.hot_eq, h.hot_eq, inv_scale, val_scale, formula _ _ hr, formula _ _ hr,
    marginal_scale, inv_scale, inv_scale, val_scale, val_scale, Matrix.mul_smul,
    Matrix.smul_mul, smul_comm, smul_add]

theorem hot_mono {P Q : Point ι} (h : P ≤ Q) {t : ℝ} (ht : 0 ≤ t) :
    hot P A t ≤ hot Q A t := by
  obtain ⟨B,e⟩ := exists_sameRows A
  have hr : B.rank = Fintype.card (Fin A.rank) := by rw [Fintype.card_fin, ← e.rank_eq]
  rw [e.hot_eq, e.hot_eq, ← inv_le_inv_iff, le_iff_val_le, formula _ _ hr, formula _ _ hr]
  refine add_le_add (le_iff_val_le.mp (inv_le_inv_iff.mpr h)) ?_
  rw [Matrix.le_iff, ← smul_sub]
  apply Matrix.PosSemidef.smul _ (sub_nonneg.mpr (Real.one_le_exp (by positivity)))
  simpa using Matrix.le_iff.mp
    (preserve Bᴴ (inv_le_inv_iff.mpr (marginal_mono B hr h)))

theorem hot_dist_le (P Q : Point ι) {t : ℝ} (ht : 0 ≤ t) :
    dist (hot P A t) (hot Q A t) ≤ dist P Q * √(Fintype.card ι) := by
  apply dist_le_of_le_scale (P.dist_nonneg Q)
  · rw [← hot_scale]
    exact hot_mono A (le_scale_dist P Q) ht
  · rw [← hot_scale, Point.dist_comm]
    exact hot_mono A (le_scale_dist Q P) ht

variable (B : Matrix ι κ ℂ)

theorem cold_scale (Q : Point ι) (s t : ℝ) :
    cold (scale s Q) B t = scale s (cold Q B t) := by
  rw [cold, inv_scale, hot_scale, inv_scale, neg_neg]
  rfl

theorem cold_mono {P Q : Point ι} (h : P ≤ Q) {t : ℝ} (ht : 0 ≤ t) :
    cold P B t ≤ cold Q B t :=
  inv_le_inv_iff.mpr (hot_mono Bᴴ (inv_le_inv_iff.mpr h) ht)

theorem cold_dist_le (P Q : Point ι) {t : ℝ} (ht : 0 ≤ t) :
    dist (cold P B t) (cold Q B t) ≤ dist P Q * √(Fintype.card ι) := by
  simpa [cold] using hot_dist_le Bᴴ P⁻¹ Q⁻¹ ht

theorem hot_antitone (Q : Point ι) : Antitone (hot Q A) := by
  intro s t hst
  obtain ⟨B,e⟩ := exists_sameRows A
  have hr : B.rank = Fintype.card (Fin A.rank) := by rw [Fintype.card_fin, ← e.rank_eq]
  rw [e.hot_eq, e.hot_eq, ← inv_le_inv_iff, le_iff, formula _ _ hr, formula _ _ hr,
    add_sub_add_left_eq_sub, ← sub_smul]
  exact ((marginal Q B hr)⁻¹.posDef.posSemidef.conjTranspose_mul_mul_same B).smul
    (sub_nonneg.mpr (by gcongr))

theorem cold_monotone (Q : Point ι) : Monotone (cold Q B) :=
  fun _ _ h ↦ inv_le_inv_iff.mpr (hot_antitone Bᴴ Q⁻¹ h)

end OAI.Probability.Langlands.Cov
