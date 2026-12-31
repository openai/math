module

public import OAI.NumberTheory.Langlands.CompactLieBasic
public import OAI.NumberTheory.Langlands.LieInstance
public import Mathlib.Algebra.Lie.Prod
import OAI.NumberTheory.Langlands.MatLie.Graph

/-!
# Lie algebra identifications
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LieAlg

variable (G H : Type*) [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]

section
variable [IsMatrixLie G] [IsMatrixLie H]
open ContinuousMonoidHom (fst snd)

private def dProd : LieAlg (G × H) →ₗ⁅ℝ⁆ LieAlg G × LieAlg H :=
  (map (fst G H)).prod (map (snd G H))

variable {G H}

private lemma exp_dProd (x : LieAlg (G × H)) (t : ℝ) :
    exp (t • x) = (exp (t • (dProd G H x).1), exp (t • (dProd G H x).2)) := by
  change _ = (exp (t • map (fst G H) x), exp (t • map (snd G H) x))
  rw [← map_smul, ← map_smul, exp_map, exp_map]
  rfl

private lemma bij_dProd : Function.Bijective (dProd G H) := by
  constructor
  · intro x y e
    exact eq_of_exp_smul fun t ↦ by rw [exp_dProd, exp_dProd y, e]
  · rintro ⟨x, y⟩
    obtain ⟨z, h⟩ := exists_exp_smul ((expParam x).prod (expParam y))
    have he t := (h t).trans (exp_dProd z t)
    exact ⟨z, Prod.ext
      (eq_of_exp_smul fun t ↦ congrArg Prod.fst (he t).symm)
      (eq_of_exp_smul fun t ↦ congrArg Prod.snd (he t).symm)⟩

variable (G H)

/-- Lie algebra of a product. -/
def prodEquiv : LieAlg (G × H) ≃ₗ⁅ℝ⁆ LieAlg G × LieAlg H :=
  LieEquiv.ofBijective _ bij_dProd

variable {G H}

lemma exp_prod (X : LieAlg (G × H)) :
    exp X = (exp (prodEquiv G H X).1, exp (prodEquiv G H X).2) := by
  simpa using! exp_dProd X 1

lemma prodEquiv_fst (X : LieAlg (G × H)) :
    (prodEquiv G H X).1 = map (ContinuousMonoidHom.fst G H) X := by rfl

lemma prodEquiv_snd (X : LieAlg (G × H)) :
    (prodEquiv G H X).2 = map (ContinuousMonoidHom.snd G H) X := by rfl

end

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma real_equiv : ∃ e : LieAlg (Multiplicative ℝ) ≃ₗ⁅ℝ⁆ ℝ,
    ∀ x, exp x = Multiplicative.ofAdd (e x) := by
  let f := MatLie.expLine (1 : ℝ)
  obtain ⟨D, hd⟩ := exists_lift LieHom.id Function.injective_id f
    (fun x ↦ MatLie.one_parameter (f.comp (expParam x)))
  have h (x) : exp x = Multiplicative.ofAdd (D x) := by
    apply Multiplicative.toAdd.injective
    apply Real.exp_injective
    have he := MatLie.expLine_apply (1 : ℝ) (exp x).toAdd
    simp only [smul_eq_mul, mul_one] at he
    rw [Real.exp_eq_exp_ℝ, ← he]
    exact hd x
  have bij : Function.Bijective D := by
    constructor
    · intro x y e
      exact eq_of_exp_smul fun _ ↦ by rw [h, h, map_smul D, map_smul D, e]
    · intro t
      obtain ⟨x, hx⟩ := exists_exp_smul (ContinuousMonoidHom.id (Multiplicative ℝ))
      exact ⟨t • x, congrArg Multiplicative.toAdd ((hx t).trans (h _)).symm⟩
  exact ⟨LieEquiv.ofBijective _ bij, h⟩

/-- Lie algebra of `Multiplicative ℝ`. -/
def equivReal : LieAlg (Multiplicative ℝ) ≃ₗ⁅ℝ⁆ ℝ :=
  real_equiv.choose

lemma exp_real (X : LieAlg (Multiplicative ℝ)) :
    exp X = .ofAdd (equivReal X) := by
  exact real_equiv.choose_spec X

end OAI.NumberTheory.Langlands.LieAlg
