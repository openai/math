module

public import OAI.NumberTheory.Transcendence.Groups.Hodge.Defs
public import OAI.NumberTheory.Transcendence.Groups.VecDescent

/-!
# Weight grading and rational weight filtrations

Opposed filtrations induce complementary subspaces in the associated graded
of the weight filtration. For a rational mixed Hodge structure we also read
the weight filtration in rational coordinates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.Hodge

section

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Associated graded at index n. -/
abbrev weightGrade (W : ℤ → Submodule ℂ V) (n : ℤ) :=
  W n ⧸ (W (n-1)).comap (W n).subtype

/-- The induced subspace. -/
def gradeImage (W : ℤ → Submodule ℂ V) (n : ℤ) (A : Submodule ℂ V) :
    Submodule ℂ (weightGrade W n) :=
  (A.comap (W n).subtype).map (Submodule.mkQ _)

open Submodule in
lemma isCompl_gradeImage {W : ℤ → Submodule ℂ V} (h : Monotone W) (n : ℤ)
    (A B : Submodule ℂ V) :
    IsCompl (gradeImage W n A) (gradeImage W n B) ↔
      (W (n-1) ⊔ (W n ⊓ A)) ⊓ (W (n-1) ⊔ (W n ⊓ B)) ≤ W (n-1) ∧
      W n ≤ W (n-1) ⊔ (W n ⊓ A) ⊔ (W n ⊓ B) := by
  have hs := mkQ_surjective ((W (n-1)).comap (W n).subtype)
  have hi := subtype_injective (W n)
  have hw : W (n-1) ≤ W n := h (by omega)
  rw [isCompl_iff, disjoint_iff_inf_le, codisjoint_iff_le_sup, gradeImage, gradeImage]
  apply and_congr
  · rw [← comap_le_comap_iff_of_surjective hs, comap_inf, comap_map_eq, comap_map_eq,
      comap_bot, ker_mkQ, ← map_le_map_iff_of_injective hi,
      Submodule.map_inf _ hi]
    simp only [Submodule.map_sup, map_comap_subtype, inf_of_le_right hw, sup_comm _ (W (n-1))]
  · rw [← comap_le_comap_iff_of_surjective hs, comap_top, ← Submodule.map_sup,
      comap_map_eq, ker_mkQ, ← map_le_map_iff_of_injective hi, map_subtype_top]
    simp only [Submodule.map_sup, map_comap_subtype, inf_of_le_right hw]
    rw [sup_comm _ (W (n-1)), ← sup_assoc]

end

end OAI.NumberTheory.Transcendence.Groups.Hodge

namespace OAI.NumberTheory.Transcendence.Groups.MHS

open Matrix

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable (M : MHS n) (N : MHS m)

/-- Rational weight filtration. -/
def rationalWeight (w : ℤ) : Submodule ℚ (n → ℚ) :=
  vecLift (algebraMap ℚ ℂ) (M.W w)

lemma mono_rationalWeight : Monotone M.rationalWeight :=
  (vecLift_mono _).comp M.opposed.monoW

lemma vecSpan_rationalWeight (w : ℤ) :
    vecSpan (algebraMap ℚ ℂ) (M.rationalWeight w) = M.W w :=
  (M.defined_W w).vecSpan_vecLift

lemma eq_rationalWeight_iff (w : ℤ) (S : Submodule ℚ (n → ℚ)) :
    S = M.rationalWeight w ↔ vecSpan (algebraMap ℚ ℂ) S = M.W w :=
  (vecSpan_injective (algebraMap ℚ ℂ)).eq_iff.symm.trans (by rw [vecSpan_rationalWeight])

lemma isHom_map_iff (f : Matrix m n ℚ) :
    M.IsHom N (f.map (algebraMap ℚ ℂ)) ↔
    (∀ w, (M.rationalWeight w).map f.mulVecLin ≤ N.rationalWeight w) ∧
    (∀ p, (M.F p).map (f.map (algebraMap ℚ ℂ)).mulVecLin ≤ N.F p) := by
  simp only [← map_vecSpan_le_vecSpan_iff (algebraMap ℚ ℂ), vecSpan_rationalWeight]
  exact ⟨fun h => ⟨h.map_W, h.map_F⟩,
    fun h => ⟨isRationalPoint_matrix_iff_range.mpr ⟨_, rfl⟩, h.1, h.2⟩⟩

end OAI.NumberTheory.Transcendence.Groups.MHS
