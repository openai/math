module

public import OAI.NumberTheory.Langlands.UDual.CompactCasimir
public import OAI.NumberTheory.Langlands.UDiff
import OAI.NumberTheory.Langlands.UDual.Schur
import OAI.NumberTheory.Langlands.URep.UDiffBasic
import OAI.NumberTheory.Langlands.LieCompact
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Casimir identities and estimates

Compact-Lie inputs to P2 trace estimates.
-/

public section

namespace OAI.NumberTheory.Langlands.UDual

open LieAlg
open scoped InnerProductSpace

variable {G : Type*} [Group G] [TopologicalSpace G] [IsCompactLie G]
  (ρ : UDual G)
  {ι κ : Type*} [Fintype ι] [Fintype κ] (b : OrthonormalBasis ι ℝ (LieAlg G))

private lemma hasDeriv (X : LieAlg G) (v : ρ.Space) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ρ.act (exp (s • X)) v)
      (ρ.act (exp (t • X)) (ρ.diffAct X v)) t := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  simpa only [zero_add, exp_add_smul, zero_smul, exp_zero, mul_one] using
    hasDerivAt_iff_isLittleO_nhds_zero.mp (ρ.urep.hasDerivAt_act (exp (t • X)) X v)

omit [IsCompactLie G] in
private lemma basis_indep (e : OrthonormalBasis κ ℝ (LieAlg G)) :
    (∑ i, (ρ.diff (b i))^2) = ∑ j, (ρ.diff (e j))^2 := by
  simp only [sq]
  calc
    _ = ∑ i, ∑ j, ρ.diff (⟪e j, b i⟫_ℝ • e j) * ρ.diff (b i) := by
      simp only [← Finset.sum_mul, ← map_sum, e.sum_repr']
    _ = ∑ j, ∑ i, ρ.diff (e j) * ρ.diff (⟪b i, e j⟫_ℝ • b i) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
        rw [map_smul, map_smul, Matrix.smul_mul, Matrix.mul_smul, real_inner_comm (e j)]
    _ = _ := by simp only [← Finset.mul_sum, ← map_sum, b.sum_repr']

private lemma scalar : ∃ z : ℂ, (∑ i, (ρ.diff (b i))^2) = z • 1 := by
  refine scalar_of_commute _ _ fun g ↦ ?_
  let e : LieAlg G ≃ₗᵢ[ℝ] LieAlg G := ⟨(Ad g).toLinearEquiv, norm_Ad g⟩
  nth_rw 1 [basis_indep _ b (b.map e)]
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [OrthonormalBasis.map_apply]
  change (ρ.urep.diff (Ad g (b i)))^2 * ρ.urep.ρ g = _
  have hm : ρ.urep.diff (Ad g (b i)) * ρ.urep.ρ g = ρ.urep.ρ g * ρ.urep.diff (b i) := by
    rw [ρ.urep.diff_Ad, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
  rw [sq, mul_assoc, hm, ← mul_assoc, hm, mul_assoc, sq]

omit [IsCompactLie G] in
private lemma act_sq {z : ℂ} (h : (∑ i, (ρ.diff (b i))^2) = z • 1) (v : ρ.Space) :
    (∑ i, ρ.diffAct (b i) (ρ.diffAct (b i) v)) = z • v := by
  have hh := congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ)) h
  simp only [sq, map_sum, map_mul, map_smul, map_one] at hh
  have := congrArg (· v) hh
  rw [sum_apply] at this
  exact this

private lemma energy {z : ℂ} (h : (∑ i, (ρ.diff (b i))^2) = z • 1) (v : ρ.Space) :
    ↑(∑ i, ‖ρ.diffAct (b i) v‖^2) = -z * (↑‖v‖ : ℂ)^2 := by
  have self (w : ρ.Space) : ⟪w,w⟫_ℂ = (↑‖w‖ : ℂ)^2 := inner_self_eq_norm_sq_to_K _
  rw [← self, neg_mul, ← inner_smul_right, ← act_sq _ _ h]
  rw [inner_sum, ← Finset.sum_neg_distrib, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Complex.ofReal_pow, ← self]
    exact ρ.urep.inner_diffAct _ _ _

omit [IsCompactLie G] in
private lemma exists_unit : ∃ v : ρ.Space, ‖v‖ = 1 :=
  ⟨EuclideanSpace.single ⟨0, dim_pos ρ⟩ 1, by simp⟩

omit [IsCompactLie G] in
lemma IsCasimir.eq {ρ : UDual G} {x : ℝ} (h : ρ.IsCasimir x) : ρ.casimir = x := by
  obtain ⟨v, hv⟩ := exists_unit ρ
  have h' : ρ.IsCasimir (Classical.epsilon ρ.IsCasimir) :=
    Classical.epsilon_spec ⟨x, h⟩
  specialize h v
  specialize h' v
  rw [hv, one_pow, mul_one] at h h'
  rw [casimir, ← h', ← h]
  exact max_eq_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma is_iff {x : ℝ} : ρ.IsCasimir x ↔
    ∀ v : ρ.Space, (∑ i, ‖ρ.diffAct (stdOrthonormalBasis ℝ (LieAlg G) i) v‖^2)
      = x * ‖v‖^2 := by
  simp only [IsCasimir, (hasDeriv ..).deriv, zero_smul, exp_zero, map_one, Module.End.one_apply]

/-- Casimir identity on matrices. -/
lemma sum_diff_sq : (∑ i, (ρ.diff (b i))^2) = (-(ρ.casimir : ℂ)) • 1 := by
  let e := stdOrthonormalBasis ℝ (LieAlg G)
  obtain ⟨z, hz⟩ := scalar ρ e
  obtain ⟨v, hv⟩ := exists_unit ρ
  let x := ∑ i, ‖ρ.diffAct (e i) v‖^2
  have hx : (x : ℂ) = -z := by simpa [hv, x] using energy ρ e hz v
  have h : ρ.IsCasimir x := (is_iff ρ).mpr fun w ↦ by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul, hx, Complex.ofReal_pow, energy ρ e hz w]
  rw [basis_indep _ b e, hz, h.eq, hx, neg_neg]

lemma sum_diffAct_sq (v : ρ.Space) :
    (∑ i, ρ.diffAct (b i) (ρ.diffAct (b i) v)) = (-(ρ.casimir : ℂ)) • v :=
  act_sq _ _ (ρ.sum_diff_sq b) v

/-- (fc:flow:casimir). -/
lemma sum_norm_diffAct_sq (v : ρ.Space) :
    (∑ i, ‖ρ.diffAct (b i) v‖^2) = ρ.casimir * ‖v‖^2 := by
  apply Complex.ofReal_injective
  rw [energy ρ b (ρ.sum_diff_sq b), neg_neg, Complex.ofReal_mul, Complex.ofReal_pow]

lemma isCasimir : ρ.IsCasimir ρ.casimir :=
  (is_iff ρ).mpr (ρ.sum_norm_diffAct_sq _)

lemma norm_diffAct_le (X : LieAlg G) (v : ρ.Space) :
    ‖ρ.diffAct X v‖ ≤ ‖X‖ * Real.sqrt ρ.casimir * ‖v‖ := by
  let e := stdOrthonormalBasis ℝ (LieAlg G)
  nth_rw 1 [← e.sum_repr' X]
  rw [map_sum, sum_apply]
  refine (norm_sum_le _ _).trans ?_
  simp only [map_smul, smul_apply, norm_smul]
  refine (Real.sum_mul_le_sqrt_mul_sqrt ..).trans ?_
  simp only [Real.norm_eq_abs, sq_abs, e.sum_sq_inner_right, sum_norm_diffAct_sq]
  rw [Real.sqrt_mul ρ.casimir_nonneg, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _), mul_assoc]

lemma norm_act_exp_sub_le (X : LieAlg G) (v : ρ.Space) :
    ‖ρ.act (exp X) v - v‖ ≤ ‖X‖ * Real.sqrt ρ.casimir * ‖v‖ := by
  simpa using convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun t _ ↦ (hasDeriv ρ X v t).differentiableAt)
    (fun t _ ↦ ((hasDeriv ρ X v t).deriv ▸
      (ρ.urep.norm_act _ _).trans_le (ρ.norm_diffAct_le X v)))
    (Set.mem_univ 0) (Set.mem_univ 1)

/-- Character loss estimate near the identity. -/
lemma sub_re_char_exp_le (X : LieAlg G) :
    ρ.dim - (ρ.char (exp X)).re ≤ (ρ.dim : ℝ) * (ρ.casimir * ‖X‖^2 / 2) := by
  change _ - (∑ i, ρ.ρ (exp X) i i).re ≤ _
  have d : (ρ.dim : ℝ) = ∑ _i : Fin ρ.dim, (1 : ℝ) := by simp
  rw [d, Complex.re_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let v : ρ.Space := EuclideanSpace.single i 1
  have hv : ‖v‖ = 1 := by simp [v]
  have ha : ‖ρ.act (exp X) v‖ = 1 := (ρ.urep.norm_act _ _).trans hv
  have hi : RCLike.re ⟪v, ρ.act (exp X) v⟫_ℂ = (ρ.ρ (exp X) i i).re :=
    congrArg Complex.re (ρ.urep.inner_single_act_single _ _ _)
  have h := pow_le_pow_left₀ (norm_nonneg _) (ρ.norm_act_exp_sub_le X v) 2
  rw [norm_sub_rev, norm_sub_sq (𝕜 := ℂ), hi, hv, ha, mul_one, mul_pow,
    Real.sq_sqrt ρ.casimir_nonneg] at h
  linarith only [h]

end OAI.NumberTheory.Langlands.UDual
