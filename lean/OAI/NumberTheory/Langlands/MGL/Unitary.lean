module

public import OAI.NumberTheory.Langlands.MGL.LocalDefs
public import Mathlib.Analysis.RCLike.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Archimedean maximal compact

Over an R-like or C-like field, membership in `maxK` is equivalent to unitarity.
-/

public section

noncomputable section

open Matrix

namespace OAI.NumberTheory.Langlands.MGL

variable {n : ℕ} {K : Type} [RCLike K]

lemma mem_maxK_iff_unitary {g : MGL n K} :
    g ∈ maxK n K ↔ g.val * g.valᴴ = 1 := by
  let e : EuclideanSpace K (Fin n) ≃ₗ[K] (Fin n → K) := WithLp.linearEquiv 2 K _
  let f := e.symm.toLinearMap ∘ₗ g.val.vecMulLinear ∘ₗ e.toLinearMap
  have h (x : EuclideanSpace K (Fin n)) : ‖x‖ = rowSize (e x) := by
    have ha : IsArch K := ⟨RCLike.norm_natCast⟩
    rw [rowSize, ite_eq_left ha]
    exact EuclideanSpace.norm_eq x
  rw [show g ∈ maxK n K ↔ ∀ x, ‖f x‖ = ‖x‖ from by
    simp_rw [mem_maxK, h]
    exact e.surjective.forall]
  rw [LinearMap.norm_map_iff_inner_map_map (𝕜 := K)]
  simp_rw [e.symm.surjective.forall]
  change (∀ x y, inner K (WithLp.toLp 2 (x ᵥ* g.val)) (WithLp.toLp 2 (y ᵥ* g.val))
    = inner K (WithLp.toLp 2 x) (WithLp.toLp 2 y)) ↔ _
  simp only [EuclideanSpace.inner_toLp_toLp, star_vecMul, dotProduct_mulVec, vecMul_vecMul]
  constructor
  · intro H
    ext i j
    simpa [Matrix.one_apply, Pi.single_apply, @eq_comm _ i j] using H (Pi.single j 1) (Pi.single i 1)
  · intro H x y; rw [H, vecMul_one]

lemma mem_maxK_iff_unitary' {g : MGL n K} :
    g ∈ maxK n K ↔ g⁻¹.val = g.valᴴ := by
  rw [mem_maxK_iff_unitary]
  exact ⟨Units.inv_eq_of_mul_eq_one_right, fun h ↦ by rw [← h, Units.mul_inv]⟩

lemma mem_maxK_iff_inv_apply {g : MGL n K} :
    g ∈ maxK n K ↔ ∀ i j, g⁻¹.val i j = star (g.val j i) := by
  rw [mem_maxK_iff_unitary', ← Matrix.ext_iff]; rfl

end OAI.NumberTheory.Langlands.MGL
