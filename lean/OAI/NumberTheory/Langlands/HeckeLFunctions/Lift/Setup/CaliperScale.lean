module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Calibers
public import Mathlib.Analysis.InnerProductSpace.Basic

/-! Calibration up to common scaling. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup

open CategoryTheory FundamentalCurve Sites Forms

variable {k : Type} [Field k] [Points k] {D : Display k}
  {P : Type} [AddCommGroup P] [Module ℝ P] [Lattice P] (U : Setup D P)
variable {C E : Display k} {Q : Type} [AddCommGroup Q] [Module ℝ Q] [Lattice Q]
  (V : Setup E Q) (F : DisplayMap C D) (G : DisplayMap C E)
  (φ : P →ₗ[ℝ] Q)
variable {U V F G φ}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
  {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℂ J]

omit [Lattice P] [Lattice Q] in
lemma scale_of_degree_imp
    {deg : P →ₗ[ℝ] ℝ} {deg' : Q →ₗ[ℝ] ℝ}
    (surj : Function.Surjective deg) (e : H ≃ₗ[ℂ] J)
    (imp : ∀ x p, ‖x‖ ^ 2 = deg p → ‖e x‖ ^ 2 = deg' (φ p)) :
    ∃ r : ℝ, 0 < r ∧
      (∀ p, deg' (φ p) = r * deg p) ∧
      (∀ x, ‖e x‖ ^ 2 = r * ‖x‖ ^ 2) ∧
      ∀ x y, inner ℂ (e x) (e y) = r * inner ℂ x y := by
  obtain ⟨p₀,hp⟩ := surj 1
  let r := deg' (φ p₀)
  have prof (p) : deg' (φ p) = r * deg p := by
    rw [mul_comm]
    have a := imp 0 (p - deg p • p₀) (by simp [hp])
    rw [map_zero, norm_zero, sq, zero_mul, map_sub, map_smul, map_sub, map_smul] at a
    exact sub_eq_zero.mp a.symm
  have norms (x) : ‖e x‖ ^ 2 = r * ‖x‖ ^ 2 := by
    obtain ⟨p,hp⟩ := surj (‖x‖ ^ 2)
    rw [imp _ _ hp.symm, prof, hp]
  refine ⟨r, ?_, prof, norms, ?_⟩
  · obtain ⟨x,hx⟩ := exists_ne (0 : H)
    have : 0 < ‖e x‖ ^ 2 := sq_pos_of_pos ((norm_pos_iff).mpr ((map_ne_zero_iff _ e.injective).mpr hx))
    rw [norms] at this
    exact pos_of_mul_pos_left this (sq_nonneg _)
  · intro x y
    rw [inner_eq_sum_norm_sq_div_four, inner_eq_sum_norm_sq_div_four]
    rw [← map_smul, ← map_add, ← map_add, ← map_sub, ← map_sub]
    simp only [← RCLike.ofReal_pow, norms, RCLike.ofReal_mul]
    ring!

/-- For calibrated spaces, a caliper relates both metrics up to common scaling. -/
lemma Caliper.scale (h : U.Caliper V F G φ)
    {f : H →ₗ[ℂ] Γₘ U.family.O} {deg : P →ₗ[ℝ] ℝ}
    {g : J →ₗ[ℂ] Γₘ V.family.O} {deg' : Q →ₗ[ℝ] ℝ}
    (c : U.Calibrated f deg) (c' : V.Calibrated g deg')
    (surj : Function.Surjective deg) (e : H ≃ₗ[ℂ] J)
    (eqn : ∀ x, (U.family.mapping_restrict F).gpull (f x) = h.mapping.gpull (g (e x))) :
    ∃ r : ℝ, 0 < r ∧
      (∀ p, deg' (φ p) = r * deg p) ∧
      (∀ x, ‖e x‖ ^ 2 = r * ‖x‖ ^ 2) ∧
      ∀ x y, inner ℂ (e x) (e y) = r * inner ℂ x y := by
  have imp (x p) (a : ‖x‖ ^ 2 = deg p) : ‖e x‖ ^ 2 = deg' (φ p) :=
    (c' _ _).mp (h.square _ (eqn x) ((c _ _).mpr a))
  exact scale_of_degree_imp surj e imp

end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup
