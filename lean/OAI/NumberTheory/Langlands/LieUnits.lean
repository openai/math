module

public import Mathlib.Topology.Algebra.Group.Units
public import OAI.NumberTheory.Langlands.CompactLieBasic
public import OAI.NumberTheory.Langlands.LieInstance
import OAI.NumberTheory.Langlands.MatLie.Graph

/-!
# Lie algebra of units
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable (A : Type*) [Ring A] [tA : TopologicalSpace A] [Algebra ℝ A] [IsTopologicalRing A]

attribute [local instance 100] LieRing.ofAssociativeRing

open LieAlg MatLie

private def Solution : Prop :=
  IsMatrixLie Aˣ ∧ ∃ e : LieAlg Aˣ ≃ₗ⁅ℝ⁆ A,
    (∀ X, (exp X).val = NormedSpace.exp (e X)) ∧
    (∀ g X, e (Ad g X) = g * e X * ↑(g⁻¹))

private lemma normed (B : Type*) [NormedRing B] [NormedAlgebra ℝ B]
    [FiniteDimensional ℝ B] : Solution B := by
  let f : Bˣ →ₜ* B := ⟨Units.coeHom B, Units.continuous_val⟩
  have : LocallyCompactSpace Bˣ := Units.isOpenEmbedding_val.locallyCompactSpace
  have : IsMatrixLie Bˣ :=
    IsMatrixLie.of_alg_embedding f.toMonoidHom Units.isOpenEmbedding_val.isEmbedding
  obtain ⟨D, h⟩ := exists_lift LieHom.id Function.injective_id f
    (fun x ↦ one_parameter (f.comp (expParam x)))
  change ∀ x, (exp x).val = NormedSpace.exp (D x) at h
  have bij : Function.Bijective D := by
    constructor
    · intro x y e
      exact eq_of_exp_smul fun t ↦ Units.ext (by rw [h, h, map_smul D, map_smul D, e])
    · intro v
      let u : Multiplicative ℝ →ₜ* Bˣ :=
        ⟨(expLine v).toMonoidHom.toHomUnits,
          Units.isOpenEmbedding_val.isInducing.continuous_iff.mpr (expLine v).continuous⟩
      obtain ⟨x, hx⟩ := exists_exp_smul u
      refine ⟨x, curve_injective fun t ↦ ?_⟩
      rw [← map_smul, ← h, ← hx]
      exact expLine_apply v t
  exact ⟨inferInstance, LieEquiv.ofBijective _ bij, h, differential_Ad (Units.coeHom _) D h⟩

variable [T2Space A] [ContinuousSMul ℝ A] [FiniteDimensional ℝ A]

open scoped Matrix.Norms.Operator in
private lemma solution : Solution A := by
  obtain ⟨n, j, hj⟩ := IsMatrixLie.algebra_embedding A
  have hi := hj.injective
  have ht := hj.toIsEmbedding.toIsInducing.eq_induced
  clear hj
  subst tA
  let := NormedRing.induced A _ j hi
  let := NormedAlgebra.induced ℝ A _ j
  exact normed _

instance (priority := 100) : IsMatrixLie Aˣ := (solution A).1

namespace LieAlg

/-- Lie algebra of the units group of a finite dimensional real algebra. -/
def equivUnits : LieAlg Aˣ ≃ₗ⁅ℝ⁆ A :=
  (solution A).2.choose

variable {A}

lemma exp_units (X : LieAlg Aˣ) :
    (exp X).val = NormedSpace.exp (equivUnits A X) := by
  exact (solution A).2.choose_spec.1 X

lemma equivUnits_Ad (g : Aˣ) (X : LieAlg Aˣ) :
    equivUnits A (Ad g X) = g * equivUnits A X * ↑(g⁻¹) := by
  exact (solution A).2.choose_spec.2 g X

end LieAlg

end OAI.NumberTheory.Langlands
