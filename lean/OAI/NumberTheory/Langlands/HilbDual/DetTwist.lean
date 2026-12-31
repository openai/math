module

public import OAI.NumberTheory.Langlands.HilbRepCentral
public import OAI.NumberTheory.Langlands.OpsBasic

/-!
# Determinant twists on the unitary dual
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HilbDual

open Langlands

open InnerProductSpace
open scoped Langlands.HilbRep

variable {n : ℕ} {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  (π : HilbDual (MGL n R))

lemma rep_detTwist (χ : Rˣ →ₜ* ℂˣ) (hχ : χ.IsUnitary) :
    (π.detTwist χ hχ).rep.IsIso (π.rep.detTwist χ) :=
  π.rep_twist _ (hχ.comp MGL.detC)

lemma detTwist_one : π.detTwist 1 ContinuousMonoidHom.IsUnitary.one = π :=
  π.twist_one

lemma detTwist_detTwist (χ η : Rˣ →ₜ* ℂˣ) (hχ : χ.IsUnitary) (hη : η.IsUnitary) :
    (π.detTwist χ hχ).detTwist η hη = π.detTwist (χ * η) (hχ.mul hη) :=
  π.twist_twist _ _ (hχ.comp MGL.detC) (hη.comp MGL.detC)

lemma dual_detTwist (χ : Rˣ →ₜ* ℂˣ) (hχ : χ.IsUnitary) :
    (π.detTwist χ hχ).dual = π.dual.detTwist χ⁻¹ hχ.inv :=
  π.dual_twist _ (hχ.comp MGL.detC)

lemma central_eq_of_iso {σ : HilbRep (MGL n R)} (h : π.rep.IsIso σ)
    {z : Rˣ} {a : ℂ} (ha : ∀ x, σ.ρ (MGL.scalar (Fin n) z) x = a • x) :
    (π.central z : ℂ) = a := by
  obtain ⟨e, he⟩ := h
  obtain ⟨x, hx⟩ := exists_ne (0 : π.rep)
  apply π.central_eq hx
  apply e.injective
  rw [he, ha, map_smul]

lemma central_detTwist (χ : Rˣ →ₜ* ℂˣ) (hχ : χ.IsUnitary) :
    (π.detTwist χ hχ).central = π.central * χ ^ n := by
  ext z
  apply central_eq_of_iso _ (π.rep_detTwist χ hχ)
  intro x
  rw [HilbRep.detTwist_ρ, ρ_scalar, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin,
    map_pow, ContinuousMonoidHom.mul_apply, ContinuousMonoidHom.pow_apply, Units.val_mul,
    ← mul_smul, mul_comm]

lemma central_dual : π.dual.central = π.central⁻¹ := by
  ext z
  apply central_eq_of_iso _ π.rep_dual
  intro y
  obtain ⟨x, rfl⟩ := (toDual ℂ π.rep).surjective y
  rw [HilbRep.conj_ρ, ρ_scalar, map_smulₛₗ]
  change _ = (↑((π.central z)⁻¹) : ℂ) • _
  rw [Units.val_inv_eq_inv_val, Complex.inv_eq_conj (π.central_unitary z)]

end OAI.NumberTheory.Langlands.HilbDual
