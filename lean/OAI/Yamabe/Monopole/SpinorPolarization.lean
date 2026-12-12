module

public import OAI.Yamabe.Monopole.TorusMatterTensor
public import OAI.Yamabe.Monopole.SpinorLift

/-!
A choice of sign on each weight space gives a complex structure on spinors that commutes
with quaternionic scalars.
-/

namespace OAI

public noncomputable section

namespace Yamabe.Monopole
open scoped Quaternion
open Complex (I)

namespace Weight

/-- Eigenvalue for `Spinor.referenceStructure`. -/
@[expose] def polarizationFactor : Weight → ℂ
  | .inl (_, _, c) => ![I, -I] c
  | .inr (_, _, d) => ![I, -I] d

@[simp] theorem polarizationFactor_inl (a b c) : polarizationFactor (.inl (a, b, c)) = ![I, -I] c := rfl
@[simp] theorem polarizationFactor_inr (a b d) : polarizationFactor (.inr (a, b, d)) = ![I, -I] d := rfl

theorem polarizationFactor_sq (w : Weight) : w.polarizationFactor ^ 2 = -1 := by
  rcases w with ⟨a, b, i⟩ | ⟨a, b, i⟩ <;> fin_cases i <;> simp

@[simp] theorem polarizationFactor_flip (w : Weight) : w.flip.polarizationFactor = -w.polarizationFactor := by
  rcases w with ⟨a, b, i⟩ | ⟨a, b, i⟩ <;> fin_cases i <;> simp [Weight.flip]

end Weight

namespace Spinor
namespace Polar

local notation "End" => Spinor →L[ℝ] Spinor

/-- Lifted gauge action as units. -/
@[expose] def rep : CoveringGaugeGroup →* Endˣ :=
  (ContinuousLinearEquiv.unitsEquiv ℝ Spinor).symm.toMonoidHom.comp gaugeLift.toMonoidHom

theorem rep_comm (g : CoveringGaugeGroup) (q : ℍ) : Commute (rep g : End) (scalar q) :=
  ContinuousLinearMap.ext (gaugeLift_scalar g q)

@[expose] def diagonal (d : DiagonalTorus) : End := rep (DiagonalTorus.lift d)

theorem diagonal_apply (d : DiagonalTorus) (v : Spinor) (w : Weight) :
    diagonal d v w = (w.char d : ℂ) * v w := by
  change gaugeLift _ v w = _
  rw [gaugeLift_eq, gaugeLift0_lift]

theorem diagonal_sq {d : DiagonalTorus} (h : ∀ w : Weight, (w.char d : ℂ) ^ 2 = -1) :
    diagonal d ^ 2 = -1 := by
  rw [pow_two]
  ext v w : 2
  change diagonal d (diagonal d v) w = (-v) w
  rw [neg_apply, diagonal_apply, diagonal_apply, ← mul_assoc, ← pow_two, h, neg_one_mul]

def ci : Circle := ⟨I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
theorem ci_coe : (ci : ℂ) = I := by rfl

@[expose] def base : DiagonalTorus := ![1, 1, ci, ci]

theorem char_base (w : Weight) : (w.char base : ℂ) = w.polarizationFactor := by
  rcases w with ⟨a, b, i⟩ | ⟨a, b, i⟩ <;> fin_cases i <;>
    simp [Weight.char_apply, Weight.coeff, Fin.prod_univ_four, base, ci_coe]

theorem char_base_sq (w : Weight) : (w.char base : ℂ) ^ 2 = -1 :=
  (char_base w).symm ▸ w.polarizationFactor_sq

end Polar

open Polar

/-- Reference complex structure on the matter representation. -/
def referenceStructure : Spinor →L[ℝ] Spinor := diagonal base

theorem referenceStructure_def : referenceStructure = diagonal base := by rfl

theorem referenceStructure_apply (v : Spinor) (w : Weight) :
    referenceStructure v w = w.polarizationFactor * v w := by
  rw [referenceStructure_def, diagonal_apply, char_base]

theorem referenceStructure_sq : referenceStructure ^ 2 = -1 := diagonal_sq char_base_sq

theorem referenceStructure_referenceStructure (v : Spinor) : referenceStructure
    (referenceStructure v) = -v :=
  DFunLike.congr_fun (show referenceStructure * referenceStructure = -1 from pow_two referenceStructure ▸ referenceStructure_sq) v

theorem referenceStructure_comm (q : ℍ) : Commute referenceStructure (scalar q) := rep_comm _ _

theorem norm_referenceStructure (v : Spinor) : ‖referenceStructure v‖ = ‖v‖ := norm_gaugeLift _ _

end Spinor
end Yamabe.Monopole

end

end OAI
