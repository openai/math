module

public import OAI.NumberTheory.Langlands.Cp.SenBasic
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Analysis.Normed.Field.Approximation

/-!
# Density

The algebraic numbers are dense in `QpBar` (by coefficient
approximation). Hence `QpBar` and `Cp` are separable. They are also
densely normed.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Polynomial TopologicalSpace

variable (p : ℕ) [Fact p.Prime]

theorem QpBar.dense_algebraic : Dense {x : QpBar p | IsAlgebraic ℚ x} := by
  rw [Metric.dense_iff]
  intro x r hr
  let f := minpoly ℚ_[p] x
  have hix : IsIntegral ℚ_[p] x := Algebra.IsIntegral.isIntegral _
  have hf : f.Monic := minpoly.monic hix
  have hd : f.natDegree ≠ 0 := (minpoly.natDegree_pos hix).ne'
  have hm : 0 < max ‖x‖ 1 := lt_max_of_lt_right zero_lt_one
  have ht : 0 < (f.natDegree : ℝ) + 1 := by positivity
  have h : 0 < (r / max ‖x‖ 1) ^ f.natDegree / (f.natDegree + 1 : ℝ) := by positivity
  have dense : DenseRange (algebraMap ℚ ℚ_[p]) := Padic.denseRange_ratCast p
  obtain ⟨g, hg, deg, coeff⟩ :=
    exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt dense hf h
  obtain ⟨y, hy, hy'⟩ := exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt h
    (show aeval x f = 0 from minpoly.aeval ..) hf (hg.map _)
    (by rw [natDegree_map, deg]) coeff (IsAlgClosed.splits _)
  rw [mul_div_cancel₀ _ ht.ne', Real.pow_rpow_inv_natCast (div_pos hr hm).le hd,
    div_mul_cancel₀ _ hm.ne'] at hy'
  refine ⟨y, ?_, g, hg.ne_zero, ?_⟩
  · rwa [Metric.mem_ball, dist_comm, dist_eq_norm]
  rw [aroots_def, map_map, ← IsScalarTower.algebraMap_eq, mem_roots', IsRoot.def,
    eval_map_algebraMap] at hy
  exact hy.2

instance : SeparableSpace (QpBar p) :=
  ⟨_, Algebraic.countable .., QpBar.dense_algebraic p⟩

instance : SeparableSpace (Cp p) :=
  (Cp.denseRange p).separableSpace (continuous_algebraMap ..)

/-- Upgrade an algebraically closed nontrivially normed field to a
densely normed field. -/
abbrev denselyNormedFieldOfIsAlgClosed (K : Type*) [NontriviallyNormedField K]
    [IsAlgClosed K] : DenselyNormedField K where
  lt_norm_lt x y hx hxy := by
    rcases hx.eq_or_lt with rfl|hx
    · exact NormedField.exists_norm_lt K hxy
    obtain ⟨a, ha⟩ := NontriviallyNormedField.non_trivial (α := K)
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖a‖ ((one_lt_div hx).mpr hxy)
    have hn' : n ≠ 0 := by rintro rfl; exact (ha.trans hn).ne (pow_zero _).symm
    obtain ⟨k, hk, hk'⟩ := exists_mem_Ico_zpow (pow_pos hx n) ha
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (a ^ (k + 1)) (Nat.pos_of_ne_zero hn')
    have e : ‖b‖ ^ n = ‖a‖ ^ (k + 1) := by rw [← norm_pow, hb, norm_zpow]
    refine ⟨b, (pow_lt_pow_iff_left₀ hx.le (norm_nonneg _) hn').mp (e.symm ▸ hk'),
      (pow_lt_pow_iff_left₀ (norm_nonneg _) (hx.trans hxy).le hn').mp ?_⟩
    rw [e, zpow_add_one₀ (zero_lt_one.trans ha).ne']
    rw [div_pow, lt_div_iff₀' (pow_pos hx n)] at hn
    exact lt_of_le_of_lt (by gcongr) hn

instance : DenselyNormedField (QpBar p) :=
  denselyNormedFieldOfIsAlgClosed _

instance : DenselyNormedField (Cp p) :=
  denselyNormedFieldOfIsAlgClosed _

example : (inferInstance : NontriviallyNormedField (Cp p)) =
    DenselyNormedField.toNontriviallyNormedField := by exact rfl

end OAI.NumberTheory.Langlands
