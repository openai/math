module

public import OAI.NumberTheory.Langlands.XParity
import OAI.NumberTheory.Langlands.FRep.SimpleBase
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# P3 rem:real — the two signs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.URep

open Function
open scoped ComplexConjugate

variable {G : Type*} [Group G] [TopologicalSpace G]
    (X : URep G)

private theorem gram_exists (c : X.Space ≃ₗ⋆[ℂ] X.Space) :
    ∃ t : X.Space →ₗ[ℂ] X.Space, ∀ x y, inner ℂ (t x) y = inner ℂ (c y) (c x) := by
  let f (x : X.Space) : X.Space →ₗ[ℂ] ℂ := {
    toFun := fun y => inner ℂ (c y) (c x)
    map_add' := by simp [inner_add_left]
    map_smul' := by simp [LinearEquiv.map_smulₛₗ, inner_smul_left] }
  let t (x : X.Space) := (InnerProductSpace.toDual ℂ X.Space).symm
    (LinearMap.toContinuousLinearMap (f x))
  have ht (x y) : inner ℂ (t x) y = inner ℂ (c y) (c x) :=
    InnerProductSpace.toDual_symm_apply
  exact ⟨{
    toFun := t
    map_add' := fun x y => ext_inner_right ℂ fun z => by
      rw [inner_add_left, ht, ht, ht, map_add, inner_add_right]
    map_smul' := fun r x => ext_inner_right ℂ fun z => by
      rw [inner_smul_left, ht, ht, LinearEquiv.map_smulₛₗ, inner_smul_right]; rfl
  }, ht⟩

private theorem gram_scalar (h : X.Simple)
    (c : X.Space ≃ₗ⋆[ℂ] X.Space) (hc : ∀ g, Function.Commute c (X.act g)) :
    ∃ r : ℝ, 0 < r ∧ ∀ x, ‖c x‖ = r * ‖x‖ := by
  obtain ⟨t,ht⟩ := gram_exists X c
  have d (g : G) : Commute t (X.act g) := by
    refine LinearMap.ext fun x => ext_inner_right ℂ fun y => ?_
    change inner ℂ (t (X.act g x)) y = inner ℂ (X.act g (t x)) y
    rw [X.inner_act, ht, ht, hc g x, hc _ y, X.inner_act, inv_inv]
  obtain ⟨a,rfl⟩ := FRep.Simple.exists_smul_of_commutes h t d
  have e (x : X.Space) : ‖c x‖ ^ 2 = ‖a‖ * ‖x‖ ^ 2 := by
    have z := congrArg norm (ht x x).symm
    change ‖_‖ = ‖inner ℂ (a • x) x‖ at z
    simpa [inner_smul_left, inner_self_eq_norm_sq_to_K, norm_mul] using z
  have : Nontrivial X.Space := FRep.Simple.nontrivial h
  obtain ⟨x,hx⟩ := exists_ne (0 : X.Space)
  have hp : 0 < ‖a‖ := by
    have hn : c x ≠ 0 := by simpa
    exact pos_of_mul_pos_left (show 0 < ‖a‖ * ‖x‖^2 by rw [← e]; positivity) (sq_nonneg _)
  refine ⟨_, Real.sqrt_pos_of_pos hp, fun y => ?_⟩
  rw [← Real.sqrt_sq (norm_nonneg (c y)), e, Real.sqrt_mul hp.le, Real.sqrt_sq (norm_nonneg y)]

private theorem anti_iso (h : X.Simple) (d : X.rep.dual.Iso X.rep) :
    ∃ j : X.Space ≃ₗᵢ⋆[ℂ] X.Space, ∀ g, Function.Commute j (X.act g) := by
  obtain ⟨c,hc⟩ := X.rep_UNITARY.anti_dual d
  change X.Space ≃ₗ⋆[ℂ] X.Space at c
  change ∀ g, Function.Commute c (X.act g) at hc
  obtain ⟨r,hr,e⟩ := gram_scalar X h c hc
  let s := LinearEquiv.smulOfNeZero ℂ X.Space (r : ℂ)⁻¹ (by simp [hr.ne'])
  refine ⟨⟨c.trans s, ?_⟩, ?_⟩
  · intro x
    change ‖(r : ℂ)⁻¹ • c x‖ = _
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le, e,
      inv_mul_cancel_left₀ hr.ne']
  · intro g x
    change (r : ℂ)⁻¹ • c (X.act g x) = X.act g ((r : ℂ)⁻¹ • c x)
    rw [hc g x, map_smul]

theorem signed (h : X.Simple) (d : X.rep.dual.Iso X.rep) :
    ∃ (j : X.Space ≃ₗᵢ⋆[ℂ] X.Space) (ε : ℂ),
      (∀ g, Function.Commute j (X.act g)) ∧ (ε = 1 ∨ ε = -1) ∧
      ∀ x, j (j x) = ε • x := by
  obtain ⟨j,hj⟩ := anti_iso X h d
  let f : X.Space →ₗ[ℂ] X.Space := (j.trans j).toLinearEquiv.toLinearMap
  obtain ⟨ε,e⟩ := FRep.Simple.exists_smul_of_commutes h f (by
    intro g
    refine LinearMap.ext fun x => ?_
    change j (j (X.act g x)) = X.act g (j (j x))
    rw [hj g x, hj g (j x)])
  have eq (x : X.Space) : j (j x) = ε • x := LinearMap.congr_fun e x
  refine ⟨j,ε,hj,?_,eq⟩
  have : Nontrivial X.Space := FRep.Simple.nontrivial h
  obtain ⟨x,hx⟩ := exists_ne (0 : X.Space)
  have he : conj ε = ε := by
    have p := eq (j x)
    rw [eq x, LinearIsometryEquiv.map_smulₛₗ] at p
    exact smul_left_injective ℂ (show j x ≠ 0 by simpa) p
  have hn : ‖ε‖ = 1 := by
    apply mul_right_cancel₀ (norm_ne_zero_iff.mpr hx)
    rw [← norm_smul, ← eq]
    simp
  rw [← sq_eq_one_iff]
  rw [sq, ← he]
  nth_rw 1 [he]
  rw [Complex.mul_conj, ← Complex.sq_norm, hn]
  simp

end OAI.NumberTheory.Langlands.URep
