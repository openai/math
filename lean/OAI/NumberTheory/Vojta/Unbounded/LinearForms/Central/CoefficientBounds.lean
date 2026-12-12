module

public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.Grid
public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central

open Real MvPolynomial OAI.NumberTheory.ABC.Decoder
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {s r d m M D : ℕ}

private theorem point_norm (j : Node r m) (i : Fin r) :
    ‖point ℤ j i‖ ≤ (m : ℝ) := by
  simp [point, (j i).isLt.le]

private theorem shifted {t : Fin r → ℤ}
    (ht : ∀ i, ‖t i‖ ≤ (m : ℝ)) {b : ℝ} {f : MvPolynomial (Fin r) ℤ}
    (deg : f.totalDegree ≤ D) (size : ‖f‖ ≤ exp b) :
    ‖translate t f‖ ≤ exp (b + D * m) := by
  have one : 1 ≤ exp (m : ℝ) := one_le_exp (by positivity)
  rw [exp_add, exp_nat_mul]
  refine (norm_bind₁_le_pow one ?_ f).trans ?_
  · intro i
    refine (norm_add_le ..).trans (le_trans ?_ (add_one_le_exp _))
    rw [norm_C, norm_X]
    gcongr
    exact ht i
  · exact mul_le_mul size (pow_le_pow_right₀ one deg) (by positivity) (by positivity)

private theorem paint_norm {b : ℝ} {f : MvPolynomial (Fin r) ℤ}
    (deg : f.totalDegree ≤ D) (size : ‖f‖ ≤ exp b)
    (c : Color r m M) :
    ‖paint f c‖ ≤ exp (r * m + (M + (b + D * m))) := by
  have card : (Fintype.card (Node r m) : ℝ) ≤ exp (r * (m : ℝ)) := by
    simp only [Node, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (add_one_le_exp (m : ℝ) |>.trans' (by linarith)) r
  rw [exp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_right card (exp_pos _).le)
  rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  unfold paint
  apply norm_sum_le_of_le
  intro j _
  rw [exp_add]
  refine (norm_nsmul_le ..).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (exp_pos _).le)
  · refine le_trans ?_ (add_one_le_exp M)
    exact_mod_cast (c j).isLt.le
  · exact shifted (by simpa using point_norm j) deg size

private theorem motion_size (J : JetIndex s r d) {b : ℝ} (hb : 0 ≤ b)
    {f : MvPolynomial (Fin r) ℤ} (hD : s ≤ D) (deg : f.totalDegree ≤ D)
    (size : ‖f‖ ≤ exp b) (j : Node r m) (root : Root d) :
    |(entry (R := ℤ) (J.motion f (point ℤ j)) root : ℝ)| ≤ exp (b + D * m) := by
  rw [← Int.norm_eq_abs]
  rcases root with ⟨i, k, lt⟩
  cases k using Fin.cases with
  | zero => simp at lt
  | succ k =>
    have coef :
        (J.motion f (point ℤ j)) i k.succ =
          coeff (J.power k) (translate (point ℤ j) (J.row f i)) := by
      rw [J.motion_succ, Subsingleton.elim (Int.castRingHom ℤ) (RingHom.id ℤ),
        coeff_translate]
      rfl
    change ‖(J.motion f (point ℤ j)) i k.succ‖ ≤ _
    rw [coef]
    refine (norm_coeff_le ..).trans <|
      shifted (point_norm _) (J.degree_row f _ hD deg) ?_
    cases i using Fin.cases with
    | zero => exact size
    | succ i => simpa using one_le_exp hb

theorem JetIndex.palette_bound (J : JetIndex s r d)
    {B W : ℝ} (hB : 0 ≤ B) (hm : (m : ℝ) ≤ B * D)
    (hW : 1 ≤ W) (hs : s ≤ D) (hd : 1 ≤ D) (hD : (D : ℝ)^2 ≤ W)
    {f : MvPolynomial (Fin r) ℤ} (deg : f.totalDegree ≤ D) (size : ‖f‖ ≤ exp W)
    (c : Color r m M) (j : Node r m) (root : Root d) :
    |(entry (R := ℤ) (J.motion (paint f c) (point ℤ j)) root : ℝ)| ≤
      exp ((1 + (r + 2) * B + M) * W) := by
  have nW : 0 ≤ W := zero_le_one.trans hW
  refine (motion_size J (by positivity) hs ((degree_paint ..).trans deg)
    (paint_norm deg size c) j root).trans ?_
  rw [exp_le_exp]
  have hd' : (1 : ℝ) ≤ D := by exact_mod_cast hd
  have v : (D : ℝ) * m ≤ B * W :=
    calc
      _ ≤ (D : ℝ) * (B * D) := by gcongr
      _ = B * D^2 := by ring
      _ ≤ _ := by gcongr
  have u : (m : ℝ) ≤ B * W := (le_mul_of_one_le_left (by positivity) hd').trans v
  linear_combination (r : ℝ) * u + 2 * v + (M : ℝ) * hW

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
