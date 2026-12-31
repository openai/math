module

public import OAI.NumberTheory.Langlands.MGL
import OAI.NumberTheory.Langlands.HilbRep.Schur
import OAI.NumberTheory.Langlands.BasicTop
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Central character of an irreducible unitary representation
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped InnerProductSpace

theorem HilbRep.exists_central {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] [ContinuousInv H]
    (π : HilbRep G) (hu : π.Unitary) (hi : π.Irred)
    (i : H →* G) (hc : Continuous i) (h : ∀ z g, Commute (i z) g) :
    ∃ χ : H →ₜ* ℂˣ, ∀ z x, π.ρ (i z) x = (χ z : ℂ) • x := by
  have := hi.nontrivial
  obtain ⟨y, hy⟩ := exists_norm_eq π zero_le_one
  have hyy : ⟪y, y⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hy]; simp
  let c (z : H) := ⟪y, π.ρ (i z) y⟫_ℂ
  have he (z : H) (x : π) : π.ρ (i z) x = c z • x := by
    have ht : π.Intertwines π (π.ρ (i z)) :=
      HilbRep.intertwines_iff_commute.mpr fun g => (h z g).map π.ρ
    obtain ⟨a, ha⟩ := ht.exists_scalar hu hi
    simp only [c, ha, smul_apply, one_apply_eq_self, inner_smul_right, hyy, mul_one]
  let f : H →* ℂ :=
    { toFun := c
      map_one' := by simp only [c, map_one, one_apply_eq_self, hyy]
      map_mul' z w := by
        change ⟪y, _⟫_ℂ = _
        rw [map_mul i, π.ρ_mul, he z, inner_smul_right] }
  exact ⟨⟨f.toHomUnits, continuous_unitsHom
    (continuous_const.inner ((π.continuous_ρ y).comp hc))⟩, he⟩

namespace HilbDual

open Langlands

variable {n : ℕ} {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  (π : HilbDual (MGL n R))

theorem ρ_scalar (z : Rˣ) (x : π.rep) :
    π.rep.ρ (MGL.scalar (Fin n) z) x = (π.central z : ℂ) • x :=
  Classical.epsilon_spec (π.rep.exists_central π.unitary π.irred _ MGL.continuous_scalar
    Matrix.GeneralLinearGroup.scalar_commute) z x

lemma central_unitary : π.central.IsUnitary := by
  intro z
  obtain ⟨x, hx⟩ := exists_norm_eq π.rep zero_le_one
  have h := π.unitary (MGL.scalar (Fin n) z) x
  rwa [ρ_scalar, norm_smul, hx, mul_one] at h

lemma central_eq {x : π.rep} (hx : x ≠ 0) {z : Rˣ} {a : ℂ}
    (h : π.rep.ρ (MGL.scalar (Fin n) z) x = a • x) :
    (π.central z : ℂ) = a :=
  smul_left_injective ℂ hx ((π.ρ_scalar z x).symm.trans h)

end HilbDual

end OAI.NumberTheory.Langlands
