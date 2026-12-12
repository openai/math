module

public import OAI.NumberTheory.Transcendence.Deep.N.Cloud
public import OAI.NumberTheory.Transcendence.Curves.Taylor.Spectral
public import Mathlib.NumberTheory.Padics.Complex
import OAI.NumberTheory.Transcendence.Curves.Taylor.Growth

/-!
# Generic sheets

Basics of the generic Gauss-field sheet algebra and its spectral value.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep.PX

open Curves

variable (p : ℕ) [Fact p.Prime] {L : Line ℚ} (A : Cover L)

theorem finrank_H : Module.finrank (K p) (H p A) = A.deg :=
  Module.finrank_baseChange

theorem ext_H {x y : H p A}
    (h : ∀ a : H p A →ₐ[K p] C p, a x = a y) : x = y :=
  (Sol.isSplitting (algebraMap (K p) (C p))).isChange.injective
    (algebraMap (K p) (C p)).injective
    (funext (fun a ↦ h (Sol.equivAlgHom a)))

def fiberEquiv :
    (H p A →ₐ[K p] C p) ≃ A.Fiber (algebraMap ℚ (C p)) (Xc p) :=
  ((AlgHom.liftEquiv L.R (K p) A (C p)).symm.trans Sol.equivAlgHom.symm).trans
    (A.fiberEquiv _ (good L (transcendental_Xc p))).symm

@[simp] theorem fiberEquiv_apply (a) (x) :
    (fiberEquiv p A a).val x = a (ι p A x) := rfl

theorem spectral_generic {x : A} (hx : x ∈ A.reg) {M : ℝ} (hM : 0 ≤ M) :
    A.spectral (algebraMap ℚ ℂ_[p]) x ≤ M ↔
      ∀ a : H p A →ₐ[K p] C p, ‖a (ι p A x)‖ ≤ M := by
  rw [(A.spectralBounds_ultra _).congr (A.spectralBounds_ultra (algebraMap ℚ (C p))) _ hx,
    Cover.gauss_iff (isGauss_Xc p) hx hM]
  · exact (fiberEquiv p A).symm.forall_congr_left
  · intro a
    rw [IsScalarTower.algebraMap_apply ℚ ℚ_[p] ℂ_[p],
      IsScalarTower.algebraMap_apply ℚ ℚ_[p] (C p),
      norm_algebraMap', norm_algebraMap']

/-- Spectral value. -/
def sheetNorm (x : H p A) : ℝ :=
  ⨆ a : H p A →ₐ[K p] C p, ‖a x‖

theorem sheetNorm_nonneg (x) : 0 ≤ sheetNorm p A x :=
  Real.iSup_nonneg fun _ ↦ norm_nonneg _

theorem le_sheetNorm (x) (a : H p A →ₐ[K p] C p) :
    ‖a x‖ ≤ sheetNorm p A x :=
  le_ciSup (Set.finite_range (fun b ↦ ‖b x‖)).bddAbove a

theorem sheetNorm_le {x} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ a : H p A →ₐ[K p] C p, ‖a x‖ ≤ M) : sheetNorm p A x ≤ M :=
  Real.iSup_le h hM

theorem zero_of_sheetNorm_zero (x) (hx : sheetNorm p A x = 0) : x = 0 :=
  ext_H p A (fun a ↦ by
    rw [map_zero]
    exact norm_le_zero_iff.mp ((le_sheetNorm ..).trans hx.le))

theorem sheetNorm_ι {x : A} (hx : x ∈ A.reg) :
    sheetNorm p A (ι p A x) = A.spectral (algebraMap ℚ ℂ_[p]) x :=
  le_antisymm
    (sheetNorm_le p A (A.spectral_nonneg ..)
      ((spectral_generic p A hx (A.spectral_nonneg ..)).mp le_rfl))
    ((spectral_generic p A hx (sheetNorm_nonneg ..)).mpr (le_sheetNorm p A _))

end OAI.NumberTheory.Transcendence.Deep.PX
