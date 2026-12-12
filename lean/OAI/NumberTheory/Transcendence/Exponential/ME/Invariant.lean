module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.J
public import OAI.NumberTheory.Transcendence.Exponential.ME.Order
import OAI.NumberTheory.Transcendence.Exponential.ME.Level
import OAI.NumberTheory.Transcendence.Exponential.ME.Hermite
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing

/-! # j-invariant, differentiation and valence bound

The sum of orders of a level-one form of weight 12w is at most w at
points of ℍ having distinct j-values and away from j=0, 1728.
Use the level-one structure theorem to write as a polynomial in j
times Δ^w, and Ramanujan's equations to show j is a local parameter
at such points.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular

open Complex Derivative EisensteinSeries Filter ModularForm
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Real Topology

local notation "ω" => 2 * π * I

open OAI.NumberTheory.Transcendence.MixedTate.Elliptic

lemma holo_discr : MDiff discriminant := ModularFormClass.holo CuspForm.discriminant

lemma holo_j : MDiff j :=
  ((ModularFormClass.holo E₄).pow _).div holo_discr discriminant_ne_zero

lemma j_sub (z : ℍ) : j z - 1728 = E₆ z ^ 2 / discriminant z := by
  rw [j]
  field_simp [discriminant_ne_zero]
  rw [discriminant_eq_E₄_cube_sub_E₆_sq]
  ring

lemma hasDerivAt_discr (z : ℍ) :
    HasDerivAt (discriminant ∘ ofComplex) (ω * E2 z * discriminant z) z := by
  have he : discriminant ∘ ofComplex = fun w =>
      ((E₄ ∘ ofComplex) w ^ 3 - (E₆ ∘ ofComplex) w ^ 2) / 1728 :=
    funext fun w => discriminant_eq_E₄_cube_sub_E₆_sq _
  rw [he, discriminant_eq_E₄_cube_sub_E₆_sq]
  convert! (((hasDerivAt_E4 z).pow 3).sub ((hasDerivAt_E6 z).pow 2)).div_const 1728 using 1
  simp only [Function.comp_apply, ofComplex_apply]
  ring

lemma hasDerivAt_j (z : ℍ) :
    HasDerivAt (j ∘ ofComplex) (-(ω) * E₄ z ^ 2 * E₆ z / discriminant z) z := by
  convert! ((hasDerivAt_E4 z).pow 3).div (hasDerivAt_discr z)
      (discriminant_ne_zero _) using 1
  simp only [Pi.pow_apply, Function.comp_apply, ofComplex_apply]
  field_simp [discriminant_ne_zero]
  ring

lemma j'_eq (z : ℍ) : j' z = -(ω) * E₄ z ^ 2 * E₆ z / discriminant z :=
  (hasDerivAt_j z).deriv

lemma j'_ne {z : ℍ} (ha : E₄ z ≠ 0) (hb : E₆ z ≠ 0) : j' z ≠ 0 := by
  rw [j'_eq]
  exact div_ne_zero (mul_ne_zero
    (mul_ne_zero (neg_ne_zero.mpr two_pi_I_ne_zero) (pow_ne_zero _ ha)) hb)
    (discriminant_ne_zero _)

open Polynomial

lemma polynomial_order {p : ℂ[X]} (hp : p ≠ 0) (z : ℂ) :
    analyticOrderAt (fun x => p.eval x) z = p.rootMultiplicity z := by
  obtain ⟨q, hq, hn⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp z
  rw [(p.differentiable.analyticAt z).analyticOrderAt_eq_natCast]
  refine ⟨_, q.differentiable.analyticAt z, (dvd_iff_isRoot.not.mp hn),
    Eventually.of_forall fun x => ?_⟩
  simpa using congrArg (eval x) hq

variable {w : ℕ}

private lemma as_poly_j_aux {f : ℍ → ℂ} (hf : LevelPoly ⊤ (12 * w) f) :
    ∃ p : ℂ[X], p.natDegree ≤ w ∧ ∀ z, f z = discriminant z ^ w * p.eval (j z) := by
  induction hf with
  | zero => exact ⟨0, by simp⟩
  | add _ _ ih ih' =>
    obtain ⟨p, hp, he⟩ := ih
    obtain ⟨q, hq, he'⟩ := ih'
    exact ⟨p+q, (natDegree_add_le _ _).trans (max_le hp hq), fun z =>
      by rw [Pi.add_apply, he, he', eval_add, mul_add]⟩
  | term a b c hb hw t _ =>
    obtain rfl : b = 0 := by omega
    obtain ⟨m, rfl, rfl⟩ : ∃ m : ℕ, a = 3 * m ∧ w = m+c := ⟨a/3, by omega⟩
    refine ⟨C t * X ^ m, ?_, fun z => ?_⟩
    · compute_degree!
    · dsimp only
      rw [pow_mul, pow_zero, mul_one, eval_mul, eval_pow, eval_X, eval_C,
        j, div_pow, pow_add]
      field_simp [discriminant_ne_zero]

lemma as_poly_j (F : ModularForm 𝒮ℒ (12 * w)) :
    ∃ p : ℂ[X], p.natDegree ≤ w ∧ ∀ z, F z = discriminant z ^ w * p.eval (j z) :=
  as_poly_j_aux (level_poly F ((QOver.iff_coeff F).mpr fun _ => trivial))

/-- Valence bound at points with nonzero E₄ and E₆. -/
theorem sum_orders_le {ι : Type*} [Fintype ι] (F : ModularForm 𝒮ℒ (12 * w)) (hF : F ≠ 0)
    (z : ι → ℍ) (hinj : Function.Injective (j ∘ z))
    (hz : ∀ i, E₄ (z i) ≠ 0 ∧ E₆ (z i) ≠ 0)
    (N : ι → ℕ) (h : ∀ i, N i ≤ ord (z i) F) :
    ∑ i, N i ≤ w := by
  obtain ⟨p, hp, he⟩ := as_poly_j F
  have hn : p ≠ 0 := by
    rintro rfl
    exact hF (DFunLike.ext _ _ (fun x => by rw [he, eval_zero, mul_zero]; rfl))
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) ((Hermite.sum_multiplicity_le p hinj).trans hp)
  specialize h i
  have ha := (an holo_discr (z i)).pow w
  have hb := an holo_j (z i)
  rw [funext he, ord] at h
  change ↑(N i) ≤ analyticOrderAt
    ((discriminant ∘ ofComplex) ^ w * ((fun x => p.eval x) ∘ (j ∘ ofComplex))) _ at h

  rw [analyticOrderAt_mul ha ((p.differentiable.analyticAt _).comp hb),
    ha.analyticOrderAt_eq_zero.mpr (pow_ne_zero _ (discriminant_ne_zero _)),
    zero_add, analyticOrderAt_comp_of_deriv_ne_zero hb (j'_ne (hz i).1 (hz i).2),
    polynomial_order hn, Function.comp_apply, ofComplex_apply] at h
  simpa using h

end OAI.NumberTheory.Transcendence.Exponential.ME.Modular
