module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Funds

/-!
# Collecting charges at a scale
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands
open CategoryTheory DG

variable {A B C : DGCat.{0}}

namespace DG.DMap

/-- Pull back a charge with scale normalization. -/
def collect (F : A ⟶ B) (r : ℝ) : (B.Obj → ℂ) →ₗ[ℂ] (A.Obj → ℂ) where
  toFun q := r⁻¹ • F.pull q
  map_add' p q := funext fun X => smul_add r⁻¹ (p (F.h.obj X)) (q (F.h.obj X))
  map_smul' a q := funext fun X => smul_comm (r⁻¹) a (q (F.h.obj X))

variable (F : A ⟶ B) (r : ℝ) (q : B.Obj → ℂ)

theorem collect_apply (X : A.Obj) :
    F.collect r q X = r⁻¹ • q (F.h.obj X) := rfl

@[simp] theorem collect_one : F.collect 1 q = F.pull q :=
  funext fun X => by rw [collect_apply, inv_one, one_smul]; rfl

theorem collect_eq_iff (hr : r ≠ 0) {p} :
    F.collect r q = p ↔ F.pull q = r • p :=
  inv_smul_eq_iff₀ hr

theorem collect_eq_iff_forall (hr : r ≠ 0) {p} :
    F.collect r q = p ↔ ∀ X, q (F.h.obj X) = r • p X :=
  (F.collect_eq_iff r q hr).trans funext_iff

end DG.DMap

namespace IsCharge

variable [Stable C] {q : C.Obj → ℂ} (h : IsCharge (C := C.triCat) q)
include h

theorem collect [Stable A] (F : A ⟶ C) (r) :
    IsCharge (C := A.triCat) (F.collect r q) := by
  intro X Y Z e
  change r⁻¹ • F.pull q Y = r⁻¹ • F.pull q X + r⁻¹ • F.pull q Z
  rw [h.pull F e, smul_add]

theorem collect_id : (DMap.collect (𝟙 C) 1) q = q := by
  rw [DMap.collect_one, h.pull_id]

theorem collect_comp (F : A ⟶ B) (G : B ⟶ C) (r s) :
    (F ≫ G).collect (r * s) q = F.collect r (G.collect s q) := by
  change (r * s)⁻¹ • ((F ≫ G).pull q) = _
  rw [mul_inv, mul_smul, h.pull_comp]
  rfl

theorem inv_collect (F : A ⟶ C) [IsIso F] {r : ℝ} (hr : r ≠ 0) :
    (inv F).collect r⁻¹ (F.collect r q) = q := by
  rw [← h.collect_comp, IsIso.inv_hom_id, inv_mul_cancel₀ hr, h.collect_id]

theorem collect_inv (F : C ⟶ A) [IsIso F] {r : ℝ} (hr : r ≠ 0) :
    F.collect r ((inv F).collect r⁻¹ q) = q := by
  rw [← h.collect_comp, IsIso.hom_inv_id, mul_inv_cancel₀ hr, h.collect_id]

end IsCharge

namespace LatticeModifications.Lab.Venue

variable {ι κ : Type} {L : Lab ι} {M : Lab κ}
  {V : Venue L} {W : Venue M} {z : ι → ℂ} {w : κ → ℂ}
  {q : W.C.Obj → ℂ} {k r : ℝ} {F : V.C ⟶ W.C}

theorem Funds.collect_quotes (h : W.Funds w k q) (f : V.P.Quotes W.P F.h.obj z w r) :
    V.Funds z k (F.collect r q) := by
  intro X
  rw [DMap.collect_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr f.pos),
    inv_mul_le_iff₀ f.pos, mul_left_comm, ← f.mass]
  exact h _

theorem Through.collect_quotes (h : W.Through w q) (f : V.P.Quotes W.P F.h.obj z w r) :
    V.Through z (F.collect r q) := by
  obtain ⟨k, b⟩ := h.bound
  exact ⟨h.isCharge.collect F r, k, b.collect_quotes f⟩

end LatticeModifications.Lab.Venue
end OAI.NumberTheory.Langlands
