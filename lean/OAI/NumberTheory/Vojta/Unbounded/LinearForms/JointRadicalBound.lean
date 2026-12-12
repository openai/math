module

public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.UniformBound
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.JointRadical
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations
import OAI.NumberTheory.Vojta.Unbounded.RadicalProperties
import OAI.NumberTheory.Vojta.Unbounded.RamificationMean
import OAI.NumberTheory.ABC.Curve.HomogeneousEvaluation

noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms
open OAI.NumberTheory.Transcendence.Arith
open Gauge hiding height
open MvPolynomial
open Fintype (card)

variable {ι K : Type} [Field K]

namespace JointRadicalBound

/-! ### Frames -/

private def a (z : ι → K) : Option (ι × Bool) → K
  | none => 1
  | some (i, false) => z i
  | some (i, true) => 1 - z i

private lemma a_ne {z : ι → K} (h₀ : ∀ i, z i ≠ 0) (h₁ : ∀ i, z i ≠ 1) :
    ∀ i, a z i ≠ 0 := by
  rintro (_ | ⟨i, _|_⟩)
  · exact one_ne_zero
  · exact h₀ i
  · exact sub_ne_zero.mpr (Ne.symm (h₁ i))

private def idx (b : ι → Bool) : Option ι → Option (ι × Bool)
  | none => none
  | some i => some (i, b i)

private def base : ι → Bool := fun _ => false

section

variable [DecidableEq ι] {R : Type} [Ring R]

private def mat (R : Type) [Ring R] (b : ι → Bool) : Matrix (Option ι) (Option ι) R :=
  Matrix.of fun i j => if i.elim false b then
    (if none = j then 1 else 0) - (if i = j then 1 else 0)
  else (if i = j then 1 else 0)

private lemma mat_map (b : ι → Bool) :
    (mat ℤ b).map (Int.castRingHom R) = mat R b := by
  ext
  simp only [Matrix.map_apply, mat, Matrix.of_apply]
  split_ifs <;> simp

variable [Fintype ι]

private lemma mat_mulVec (b : ι → Bool) (x : Option ι → R) (i : Option ι) :
    (mat R b).mulVec x i = if i.elim false b then x none - x i else x i := by
  cases h : i.elim false b <;>
    simp [mat, Matrix.mulVec, dotProduct, h, sub_mul, ite_mul, Finset.sum_sub_distrib]

private lemma mat_mul (b : ι → Bool) :
    mat ℤ b * mat ℤ b = 1 := by
  refine Matrix.ext_of_mulVec_single fun _ => ?_
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
  ext i
  simp only [mat_mulVec]
  cases h : i.elim false b <;> simp

private def frame (b : ι → Bool) : (Matrix (Option ι) (Option ι) ℤ)ˣ :=
  ⟨_, _, mat_mul b, mat_mul b⟩

private lemma relation (z : ι → K) (b : ι → Bool) :
    ((frame b).val.map (Int.castRingHom K)).mulVec (a z ∘ idx b) = a z ∘ idx base := by
  rw [show (frame b).val = mat ℤ b from rfl, mat_map]
  funext i
  rw [mat_mulVec]
  cases i with
  | none => rfl
  | some i => cases h : b i <;> simp [idx, h, base, a]

end

/-! ### Exception -/

private def chart (P : MvPolynomial (Option ι) ℚ) : MvPolynomial ι ℚ :=
  bind₁ (fun i => i.elim 1 X) P

private lemma aeval_chart [Algebra ℚ K] (P : MvPolynomial (Option ι) ℚ) (z : ι → K) :
    aeval z (chart P) = aeval (a z ∘ idx base) P := by
  rw [chart, aeval_bind₁]
  have : (fun i : Option ι => aeval z (i.elim 1 X : MvPolynomial ι ℚ)) = a z ∘ idx base := by
    funext i
    cases i <;> simp [idx, base, a]
  rw [this]

private lemma chart_ne {P : MvPolynomial (Option ι) ℚ} {d : ℕ}
    (hp : P ≠ 0) (hd : P.IsHomogeneous d) :
    chart P ≠ 0 := by
  intro h
  apply mul_ne_zero hp (X_ne_zero none)
  apply (hd.mul (isHomogeneous_X _ _)).eq_zero_of_forall_eval_eq_zero
  intro x
  rw [map_mul, eval_X, ← aeval_eq_eval]
  rcases eq_or_ne (x none) 0 with h₀|h₀
  · rw [h₀, mul_zero]
  let z (i : ι) := x (some i) / x none
  have hx : x none • (a z ∘ idx base) = x := by
    funext i
    cases i <;> simp [idx, base, a, z, mul_div_cancel₀ _ h₀]
  nth_rw 1 [← hx]
  rw [OAI.NumberTheory.ABC.Curve.aeval_smul hd, ← aeval_chart, h, map_zero, mul_zero, zero_mul]

/-! ### Height calculation -/

variable [NumberField K]

private lemma radical_a (z : ι → K) :
    radical (a z) = mean (jointRad z) := by
  classical
  rw [radical_eq_mean]
  congr 1
  funext v
  unfold localRad jointRad
  refine if_congr ⟨fun h i => ?_, fun h => ?_⟩ rfl rfl
  · have ht := h (some (i, true)) none
    have hf := h (some (i, false)) none
    simp only [a, map_one] at ht hf
    exact ⟨hf, ht⟩
  · have hall : ∀ i, v.abv (a z i) = 1 := by
      rintro (_ | ⟨i, _|_⟩)
      · exact map_one _
      · exact (h i).1
      · exact (h i).2
    exact fun i j => (hall i).trans (hall j).symm

variable [Fintype ι]

private def sel (z : ι → K) (v : Place K) (i : ι) : Bool :=
  decide (v.abv (1 - z i) ≤ v.abv (z i))

private lemma hasMean_sel (z : ι → K) (i : ι) :
    HasMean (fun v => lam (a z) v (idx (sel z v) (some i)))
      (projectiveHeight (a z) + height ((1 - z i) / z i)) := by
  have eq : (fun v => lam (a z) v (idx (sel z v) (some i))) = fun v =>
      Real.log (v.abvMax (a z)) + Real.log (max (v.abv (1 - z i)) (v.abv (z i)))
        - Real.log (v.abv (z i)) - Real.log (v.abv (1 - z i)) := by
    funext v
    rw [lam, idx, sel]
    by_cases h : v.abv (1 - z i) ≤ v.abv (z i)
    · rw [decide_eq_true h, a, max_eq_right h]
      ring
    · rw [decide_eq_false h, a, max_eq_left (le_of_not_ge h)]
      ring
  rw [eq]
  simpa only [abv_place, sub_zero] using
    ((((OAI.NumberTheory.ABC.hasMean_projectiveHeight (Set.finite_range (a z))).add
      (OAI.NumberTheory.ABC.hasMean_height_div (1 - z i) (z i))).sub (hasMean_log (z i))).sub
        (hasMean_log (1 - z i)))

private lemma mean_sel (z : ι → K) :
    mean (fun v => ∑ j, lam (a z) v (idx (sel z v) j)) =
      card (Option ι) * projectiveHeight (a z) + ∑ i, height ((1 - z i) / z i) := by
  simp_rw [Fintype.sum_option]
  rw [Fintype.card_option, Nat.cast_add, Nat.cast_one, add_comm _ 1, add_mul, one_mul, add_assoc]
  apply HasMean.eq
  refine (hasMean_lam (a z) none).add ?_
  simpa [Finset.sum_add_distrib] using
    hasMean_sum (s := Finset.univ) (fun i _ => hasMean_sel z i)

private lemma pair_height {z : ι → K} (h₀ : ∀ i, z i ≠ 0) :
    ∑ i, height (z i) ≤ card ι * Real.log 2 + ∑ i, height ((1 - z i) / z i) := by
  rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have heq : 1 + (1 - z i) / z i = (z i)⁻¹ := by field_simp [h₀]; ring
  simpa [heq] using height_add_le 1 ((1 - z i) / z i)

private lemma height_a (z : ι → K) :
    projectiveHeight (a z) ≤ card ι * Real.log 2 + 2 * ∑ i, height (z i) := by
  refine (projectiveHeight_le_affineHeight _).trans ((affineHeight_le_sum _).trans ?_)
  rw [Fintype.sum_option, a, height_one, zero_add, Fintype.sum_prod_type, Finset.mul_sum,
    ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Fintype.sum_bool, a, a, two_mul, ← add_assoc]
  exact add_le_add (by simpa using height_sub_le 1 (z i)) le_rfl

/-! ### Conclusion -/

private lemma arith {η h H l n h' f R C B : ℝ}
    (ηpos : 0 < η) (H0 : 0 ≤ H) (l0 : 0 ≤ l) (B1 : 1 ≤ B)
    (comp₁ : h ≤ l + h') (comp₂ : H ≤ l + 2 * h) (factor : f ≤ n + η / 2)
    (bound : n * H + h' ≤ f * H + R + C * B) :
    (1 - η) * h ≤ R + (C + (1 + η / 2) * l) * B := by
  linear_combination comp₁ + (η / 2) * comp₂ + H * factor + bound +
    ((1 + η / 2) * l) * B1

open Filter in
private lemma exists_E (α γ : Type) [Fintype α] [Fintype γ] {η : ℝ} (hp : 0 < η) :
    ∃ E : ℕ, 10 * card α ≤ E ∧ factor α γ E ≤ card α + η / 2 := by
  simp only [factor, add_le_add_iff_left]
  exact ((eventually_ge_atTop _).and <|
    (tendsto_const_div_atTop_nhds_zero_nat _).eventually_le_const (by positivity)).exists

public theorem of_forms {deg} (forms : UniformFormsBound deg) : JointRadicalBound := by
  classical
  intro ι _ η hp
  cases isEmpty_or_nonempty ι
  · refine ⟨1, one_ne_zero, fun _ _ => ⟨0, ?_⟩⟩
    intro K _ _ z _ _ _
    simp [← radical_a, radical_nonneg]
  obtain ⟨E, hE, hf⟩ := exists_E (Option ι) (Option (ι × Bool)) hp
  obtain ⟨_, hforms⟩ := forms (Option ι) (ι → Bool)
  obtain ⟨P, hP, hd, bound⟩ := hforms _ idx base frame E hE
  refine ⟨chart P, chart_ne hP hd, fun u hu => ?_⟩
  obtain ⟨C, hC⟩ := bound u hu
  refine ⟨C + (1 + η / 2) * (card ι * Real.log 2), ?_⟩
  intro K _ _ z hz h₀ h₁
  rw [aeval_chart] at hz
  have h := hC K (a z) hz (a_ne h₀ h₁) (relation z) (sel z)
  rw [mean_sel, radical_a] at h
  have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  exact arith hp (projectiveHeight_nonneg _) (by positivity) (one_le_cost _ hu.le)
    (pair_height h₀) (height_a z) hf h

end JointRadicalBound
end OAI.NumberTheory.Vojta.Unbounded.LinearForms
