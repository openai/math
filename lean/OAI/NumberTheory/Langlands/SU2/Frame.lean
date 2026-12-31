module

public import OAI.NumberTheory.Langlands.SU2.Integrate

/-!
# Integrating cyclic frames
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace SU2
open LieAlg
open scoped Quaternion
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The three standard pure units. -/
def tri : Fin 3 → SU2 :=
  ![i, j, ⟨⟨0,0,0,1⟩, of_normSq (by simp [Quaternion.normSq_def'])⟩]

@[simp] theorem re_tri (r) : (tri r).re = 0 := by fin_cases r <;> rfl

variable {G : Type*} [Group G] [TopologicalSpace G] [IsCompactLie G]

private def triple (u : Fin 3 → LieAlg G) : LieAlg SU2 →ₗ[ℝ] LieAlg G where
  toFun x := (vec x).imI • u 0 + (vec x).imJ • u 1 + (vec x).imK • u 2
  map_add' x y := by
    simp only [map_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add, add_smul]
    abel
  map_smul' t x := by simp [smul_add, smul_smul]

omit [IsCompactLie G] in
private theorem triple_bracket (u : Fin 3 → LieAlg G)
    (h : ∀ r, ⁅u r, u (r+1)⁆ = (2:ℝ) • u (r+2)) (x y : LieAlg SU2) :
    triple u ⁅x,y⁆ = ⁅triple u x, triple u y⁆ := by
  have h0 : ⁅u 0,u 1⁆ = (2:ℝ) • u 2 := h 0
  have h1 : ⁅u 1,u 2⁆ = (2:ℝ) • u 0 := h 1
  have h2 : ⁅u 2,u 0⁆ = (2:ℝ) • u 1 := h 2
  simp only [triple, LinearMap.coe_mk, AddHom.coe_mk, LieHom.map_lie, add_lie, lie_add,
    smul_lie, lie_smul, lie_self]
  rw [← lie_skew (u 1) (u 0), ← lie_skew (u 2) (u 1), ← lie_skew (u 0) (u 2), h0,h1,h2,
    show ⁅vec x, vec y⁆ = vec x * vec y - vec y * vec x from rfl]
  simp [re_vec]
  module

/-- Given three Lie algebra elements with cyclic bracket relations,
even if not a basis of the target. -/
theorem exists_frame (u : Fin 3 → LieAlg G)
    (h : ∀ r, ⁅u r, u (r+1)⁆ = (2:ℝ) • u (r+2)) :
    ∃ q : SU2 →ₜ* G, ∀ r, LieAlg.map q (axis (tri r)) = u r := by
  let f : LieAlg SU2 →ₗ⁅ℝ⁆ LieAlg G := ⟨triple u, triple_bracket u h _ _⟩
  obtain ⟨q,hq⟩ := exists_integral f
  refine ⟨q,fun r => ?_⟩
  rw [hq]
  change triple u _ = _
  simp [triple, vec_axis]
  fin_cases r <;> simp [tri,coe_i,coe_j]

end OAI.NumberTheory.Langlands.SU2
