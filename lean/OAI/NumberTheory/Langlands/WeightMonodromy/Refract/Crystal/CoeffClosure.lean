module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Crystal.Base
import OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Crystal.Regular
import OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Crystal.Select

/-!
# Integral coefficient expansion for the crystalline rank reading
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Crystal

open Module
open scoped TensorProduct

set_option autoImplicit false

theorem expansionAPI : ExpansionAPI where
  both {p} _ {E} _ _ {B} _ _ _ _ {e} _ _ {O} {j} {β} hβ hj := by
    have hl (i : e) : β i ∈ O := by
      apply (hβ _).mpr
      intro k
      rw [Basis.repr_self, Finsupp.single_apply]
      split
      · exact ⟨1, map_one _⟩
      · exact ⟨0, map_zero _⟩
    constructor
    · have hw : ∀ V : Subring (E ⊗[ℚ_[p]] B), (∀ a ∈ O, a ⊗ₜ[ℚ_[p]] 1 ∈ V) →
            (∀ s, 1 ⊗ₜ[ℚ_[p]] j s ∈ V) → slab O j ≤ V := by
        intro V hO hS
        apply Subring.closure_le.mpr
        rintro _ (⟨a, ha, rfl⟩ | ⟨s, rfl⟩)
        · exact hO a ha
        · exact hS s
      have hX : ∀ a ∈ O, ∀ i k, algebraMap ℚ_[p] B (β.repr (a * β k) i) ∈
            j.toRingHom.range := by
        intro a ha i k
        obtain ⟨m, hm⟩ := (hβ _).mp (mul_mem ha (hl k)) i
        rw [← hm, ← IsScalarTower.algebraMap_apply]
        exact ⟨_, j.commutes m⟩
      obtain ⟨f, h1, h2⟩ := lift_expansion β j.toRingHom hj.1 O (slab O j) hw hX
      exact ⟨f, fun x ↦ h1 (feed O j x) x rfl, h2⟩
    · exact clear_expansion β p j.toRingHom hj.2 (slab O j)
        (fun i ↦ (partO O j (hl i)).property) (fun s ↦ (feed O j s).property)
  pivots {E} _ O {D} _ _ {b} a := by
    obtain ⟨g, hg, hx⟩ := select_generators O a
    refine ⟨g, hg, fun i ↦ ?_⟩
    obtain ⟨c, hc⟩ := hx i
    exact ⟨fun k ↦ c k, fun k ↦ (c k).property, hc⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Crystal
