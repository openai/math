module

public import OAI.NumberTheory.Langlands.VLimitDyadic
public import OAI.NumberTheory.Langlands.LMS.Centered
import OAI.NumberTheory.Langlands.BT.Limit

/-!
# Centering survives weak limits, via growth of dyadic powers
-/

@[expose] public section
noncomputable section

open Filter
namespace OAI.NumberTheory.Langlands.LMS

section
variable {C : Ac} [Tensor C] [Rows C] (S : LMS C) {A : Row C}

lemma cross_dyadic_self (x : S A) (k : ℕ) :
    S.cross (S.dyadic x k) (S.dyadic x k) = (2^k)^2 * S.cross x x := by
  induction k with
  | zero => simp only [pow_zero, one_pow, one_mul]; rfl
  | succ k ih =>
    change S.cross (S.mul (S.dyadic x k) _) (S.mul _ _) = _
    rw [S.cross_mul_left, S.cross_mul_right, ih, pow_succ (2:ℝ) k]
    ring

lemma norm_dyadic_sq (x : S A) (k : ℕ) :
    dist (S.dyadic x k) 0 ^ 2 =
      2^k * (dist x 0 ^ 2 + (2^k - 1) * S.cross x x) := by
  induction k with
  | zero => simp only [pow_zero, one_mul, sub_self, zero_mul, add_zero]; rfl
  | succ k ih =>
    change dist (S.mul (S.dyadic x k) _) 0 ^ 2 = _
    rw [S.dist_mul_zero_sq, S.cross_dyadic_self, ih, pow_succ (2:ℝ) k]
    ring

lemma centered_of_norm_dyadic {x : S A} (d : ℝ)
    (h : ∀ k, dist (S.dyadic x k) 0 ^ 2 ≤ 2 ^ k * d) : S.Centered x := by
  rw [S.centered_iff]
  by_contra hn
  have hp := lt_of_le_of_ne (S.cross_nonneg x) (Ne.symm hn)

  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (d / S.cross x x + 1) (by norm_num : (1:ℝ) < 2)
  specialize h k
  rw [S.norm_dyadic_sq, mul_le_mul_iff_right₀ (by positivity)] at h
  exact (not_lt.mpr ((le_add_of_nonneg_left (sq_nonneg _)).trans h))
    ((div_lt_iff₀ hp).mp (lt_sub_iff_add_lt.mpr hk))

end

variable {I : Type*} {u : Ultrafilter I}
    {C : I → Ac} [∀ i, Tensor (C i)] [∀ i, Rows (C i)]
    {D : Ac} [Tensor D] [Rows D] {R : Row.Limit u C D}
    {S : ∀ i, LMS (C i)} {T : LMS D}
    {a : ∀ i, Row (C i)} {A : Row D}
    {xs : ∀ i, S i (a i)} {x : T A} {ha : R.Rep a A}

lemma VLimit.centered_of_ae_dyadic (L : VLimit R S T) (hx : (L.row ha).Rep xs x)
    (h : ∀ᶠ i in u, (S i).Centered (xs i)) : T.Centered x := by
  obtain ⟨d, hd⟩ := hx.bounded
  apply T.centered_of_norm_dyadic (d ^ 2)
  intro k
  have he : 0 ≤ (2:ℝ)^k * d ^ 2 := by positivity
  rw [← Real.le_sqrt dist_nonneg he]
  apply (L.rep_dyadic hx k).dist_le_of_ae_le (L.row _).rep_zero
  filter_upwards [h, hd] with i hi hi'
  rw [Real.le_sqrt dist_nonneg he, (S i).norm_dyadic_sq,
    hi.cross_left, mul_zero, add_zero]
  gcongr

end OAI.NumberTheory.Langlands.LMS
