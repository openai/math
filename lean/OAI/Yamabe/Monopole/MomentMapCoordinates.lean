module

public import OAI.Yamabe.Monopole.GaugeMoment
public import OAI.Yamabe.Monopole.SpinorCoordinates

namespace OAI

@[expose] public section

noncomputable section

namespace Yamabe.Monopole

/-! Compatibility of quadratic moment coordinates with `MomentMap`. -/

namespace Spinor

open Yamabe.MomentMap (realMoment complexMoment momentSq)
open scoped RealInnerProductSpace ComplexConjugate

variable (v : Spinor) (i : Axis)

theorem moment_zero_toMomentCoordinates : moment v 0 i = realMoment (toMomentCoordinates v) i := by
  rw [← GaugeAlgebra.inner_basis_right, inner_moment_zero, real_inner_comm, real_inner_eq, realMoment,
    ← toMomentCoordinates_herm_basis, pairing_toMomentCoordinates]

theorem moment_cross_toMomentCoordinates :
    Complex.mk (moment v 1 i) (moment v 2 i) = complexMoment (toMomentCoordinates v) i := by
  rw [← GaugeAlgebra.inner_basis_right, ← GaugeAlgebra.inner_basis_right (x := moment v 2),
    inner_moment_cross, act_eq, map_smul, smul_eq_mul, complexMoment, ← toMomentCoordinates_herm_basis, omega_toMomentCoordinates]

theorem moment_one_toMomentCoordinates : moment v 1 i =
    (complexMoment (toMomentCoordinates v) i).re := by
  rw [← moment_cross_toMomentCoordinates]

theorem moment_two_toMomentCoordinates : moment v 2 i =
    (complexMoment (toMomentCoordinates v) i).im := by
  rw [← moment_cross_toMomentCoordinates]

theorem norm_moment_sq_toMomentCoordinates :
    ‖moment v‖^2 = momentSq (toMomentCoordinates v) := by
  rw [← real_inner_self_eq_norm_sq, DualityComponents.inner_eq_sum, Fin.sum_univ_three, momentSq]
  simp only [GaugeAlgebra.inner_eq, ← Finset.sum_add_distrib, moment_zero_toMomentCoordinates, moment_one_toMomentCoordinates,
    moment_two_toMomentCoordinates, Complex.normSq_apply, sq, add_assoc]

end Spinor

end Yamabe.Monopole

end

end

end OAI
