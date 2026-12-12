module

public import OAI.NumberTheory.Transcendence.MixedTate.Andre.NCross

/-! # Push and external products, with noncanonical traces -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate.Andre.SP.Back

open Betti Function

open scoped TensorProduct

variable [Kit] {X Y Z T : SP} {i j k l m n : ℤ}

/-- The trace normalization factor on products. -/
def mu (X Y : SP) : ℚ :=
  tr (X.prod Y) (box (by rw [dim_prod]; omega) ((tr X).symm 1) ((tr Y).symm 1))

lemma tr_box (x : X.H ℚ (2 * X.dim)) (y : Y.H ℚ (2 * Y.dim)) :
    tr (X.prod Y) (box (by rw [dim_prod]; omega) x y) = tr X x * tr Y y * mu X Y := by
  have hx : x = tr X x • (tr X).symm 1 := by
    apply (tr X).injective
    rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  have hy : y = tr Y y • (tr Y).symm 1 := by
    apply (tr Y).injective
    rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  conv_lhs => rw [hx, hy]
  rw [map_smul (box _), LinearMap.smul_apply, map_smul (box _ _),
    smul_smul, map_smul, smul_eq_mul, mu]

lemma mu_ne (X Y : SP) : mu X Y ≠ 0 := by
  intro h
  unfold mu at h
  rw [← TensorProduct.lift.tmul,
    map_eq_zero_iff _ (tr (X.prod Y)).injective,
    map_eq_zero_iff _ (box_injective _)] at h
  have := congrArg (fun z => TensorProduct.lid ℚ ℚ ((TensorProduct.congr (tr X) (tr Y)) z)) h
  simp at this

lemma pair_box (a : i + j = m) (b : k + l = n) (c : m + n = 2 * (X.prod Y).dim)
    (hi : i + k = 2 * X.dim) (hj : j + l = 2 * Y.dim)
    (x : X.H ℚ i) (y : Y.H ℚ j) (z : X.H ℚ k) (w : Y.H ℚ l) :
    pair (X.prod Y) c (box a x y) (box b z w) =
      Cx.sign (j*k) • (pair X hi x z * pair Y hj y w * mu X Y) := by
  rw [pair_apply, cup_box a b c hi hj, map_zsmul, tr_box]
  rfl

omit [Kit] in
lemma off_box {R : Type} [Field R]
    (high : ∀ (U : SP) {i : ℤ}, 2 * (U.dim : ℤ) < i → Subsingleton (U.H R i))
    (a : i + j = m) (b : k + l = n) (c : m + n = 2 * (X.prod Y).dim)
    (hi : i + k ≠ 2 * X.dim)
    (x : X.H R i) (y : Y.H R j) (z : X.H R k) (w : Y.H R l) :
    cupH c (box a x y) (box b z w) = 0 := by
  rw [cup_box a b c rfl rfl]
  rw [dim_prod] at c
  rcases lt_or_gt_of_ne hi with h|h
  · have := high Y (i := j+l) (by omega)
    rw [Subsingleton.elim (cupH rfl y w) 0, map_zero, smul_zero]
  · have := high X h
    rw [Subsingleton.elim (cupH rfl x z) 0, map_zero, LinearMap.zero_apply, smul_zero]

lemma pair_box_zero (a : i + j = m) (b : k + l = n) (c : m + n = 2 * (X.prod Y).dim)
    (hi : i + k ≠ 2 * X.dim)
    (x : X.H ℚ i) (y : Y.H ℚ j) (z : X.H ℚ k) (w : Y.H ℚ l) :
    pair (X.prod Y) c (box a x y) (box b z w) = 0 := by
  rw [pair_apply, off_box (fun U => highQ U) a b c hi, map_zero]

lemma box_pf (f : X.alg ⟶ Z.alg) (g : Y.alg ⟶ T.alg)
    (e : i - 2 * X.dim = k - 2 * Z.dim) (h : j - 2 * Y.dim = l - 2 * T.dim)
    (a : i + j = m) (b : k + l = n)
    (x : X.H ℚ i) (y : Y.H ℚ j) :
    box b (pf f e x) (pf g h y) =
      (mu Z T / mu X Y) • pf (bimap f g) (by rw [dim_prod, dim_prod]; omega) (box a x y) := by
  refine pair_ext (j := 2 * ((Z.prod T).dim : ℤ) - n) (by omega) (fun v => ?_)
  induction v using box_ind with
  | zero => rw [map_zero, map_zero]
  | add _ _ ih ih' => rw [map_add, map_add, ih, ih']
  | box p q c z w =>
    rw [map_smul, LinearMap.smul_apply, pf_pair, pb_bimap]
    by_cases hh : k + p = 2 * (Z.dim : ℤ)
    · have hl : l + q = 2 * (T.dim : ℤ) := by rw [dim_prod] at c; omega
      rw [pair_box b c _ hh hl, pair_box a c _ (by omega) (by omega),
        pf_pair, pf_pair, Cx.sign_eq_of_even (j := j*p)]
      · rw [smul_comm (mu Z T / _), smul_eq_mul (mu Z T / _), mul_left_comm (mu Z T / _),
          div_mul_cancel₀ _ (mu_ne X Y)]
      rw [← sub_mul]
      exact (show Even (l-j) by rw [Int.even_iff]; omega).mul_right _
    · rw [pair_box_zero b c _ hh, pair_box_zero a c _ (by omega), smul_zero]

end OAI.NumberTheory.Transcendence.MixedTate.Andre.SP.Back
