module

public import OAI.NumberTheory.Langlands.GNS
public import OAI.NumberTheory.Langlands.HilbRepOps
public import OAI.NumberTheory.Langlands.HeckeUnitary

/-!
# Characters and duality on the unitary dual
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {G : Type*} [Group G] [TopologicalSpace G]

namespace HilbRep

lemma IsIso.twist {π σ : HilbRep G} (h : π.IsIso σ) (χ : G →ₜ* ℂˣ) :
    (π.twist χ).IsIso (σ.twist χ) := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, fun g x => ?_⟩
  rw [twist_ρ, twist_ρ, map_smul, he]

end HilbRep

namespace HilbDual

open Langlands

variable (τ : HilbDual G)

lemma rep_twist (χ : G →ₜ* ℂˣ) (hχ : χ.IsUnitary) :
    (τ.twist χ hχ).rep.IsIso (τ.rep.twist χ) :=
  (HilbRep.isIso_rep_mkDual _ _).symm

lemma rep_dual : τ.dual.rep.IsIso τ.rep.conj :=
  (HilbRep.isIso_rep_mkDual _ _).symm

lemma dual_dual : τ.dual.dual = τ := by
  apply eq_of_diagonal
  simp [diagonal_dual, Set.image_image]

set_option backward.isDefEq.respectTransparency.types false in
lemma twist_one :
    τ.twist 1 ContinuousMonoidHom.IsUnitary.one = τ := by
  apply eq_of_diagonal
  simp [diagonal_twist]

lemma twist_twist (χ η : G →ₜ* ℂˣ) (hχ : χ.IsUnitary) (hη : η.IsUnitary) :
    (τ.twist χ hχ).twist η hη = τ.twist (χ * η) (hχ.mul hη) := by
  apply eq_of_diagonal
  erw [diagonal_twist, diagonal_twist, diagonal_twist, Set.image_image]
  congr 1
  ext f g
  rw [ContinuousMonoidHom.mul_apply, Units.val_mul, mul_assoc, mul_left_comm]

lemma dual_twist (χ : G →ₜ* ℂˣ) (hχ : χ.IsUnitary) :
    (τ.twist χ hχ).dual = τ.dual.twist χ⁻¹ hχ.inv := by
  apply eq_of_diagonal
  erw [diagonal_dual, diagonal_twist, diagonal_twist, diagonal_dual,
    Set.image_image, Set.image_image]
  congr 1
  ext f g
  rw [map_mul]
  congr 1
  change _ = (↑((χ g)⁻¹) : ℂ)
  rw [Units.val_inv_eq_inv_val, Complex.inv_eq_conj (hχ g)]

end HilbDual

end OAI.NumberTheory.Langlands
