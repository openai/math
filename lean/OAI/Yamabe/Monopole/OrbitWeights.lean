module
public import OAI.Yamabe.Monopole.OrbitGrade
public import OAI.Yamabe.Monopole.TorusMatterAct
import OAI.Yamabe.Monopole.OrbitPhases

namespace OAI

/-! Infinitesimal grades and stabilizers act as claimed. -/

public noncomputable section
namespace Yamabe.Monopole.Orbit

open CalibratedOrbit

@[expose] def orbitWeightAngles : CalibratedOrbit → TorusAngles
  | .regularOrbit => ![1,1,1,0]
  | .plus => ![0,1,0,-1]
  | .minus => ![0,1,0,1]

private def swt : CalibratedOrbit → TorusAngles
  | .regularOrbit => ![0,0,0,0]
  | .plus => ![1,0,1,-1]
  | .minus => ![1,0,1,1]

theorem grade_lie (i : CalibratedOrbit) : i.grade = TorusAngles.lie (orbitWeightAngles i) := by
  ext (⟨k,h⟩|⟨⟩)
  · cases i <;> fin_cases k <;> simp [grade, orbitWeightAngles]
  · rw [TorusAngles.lie_inr]; cases i <;> simp [grade, orbitWeightAngles]

private theorem stab_lie (i : CalibratedOrbit) : i.stab = TorusAngles.lie (swt i) := by
  ext (⟨k,h⟩|⟨⟩)
  · cases i <;> fin_cases k <;> simp [stab, swt]
  · rw [TorusAngles.lie_inr]; cases i <;> simp [stab, swt]

set_option maxHeartbeats 500000 in
private theorem weights (i : CalibratedOrbit) (w : Weight) (h : i.v w ≠ 0) :
    w.eval (orbitWeightAngles i) = 1 ∧ w.eval (swt i) = 0 := by
  cases i <;> rcases w with ⟨a,b,c⟩ | ⟨a,b,c⟩ <;> fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [coord, CalibratedOrbit.singular, CalibratedOrbit.regular] at h <;>
    simp [Weight.eval_apply, Weight.coeff, orbitWeightAngles, swt, Fin.sum_univ_four] <;> norm_num

theorem weight (i : CalibratedOrbit) (w : Weight) (h : i.v w ≠ 0) :
    w.eval (orbitWeightAngles i) = 1 := (weights i w h).1

theorem grade_v (i : CalibratedOrbit) : Spinor.herm i.grade i.v = i.v := by
  refine Spinor.ext fun w => ?_
  rw [grade_lie, Spinor.herm_lie]
  by_cases h : i.v w = 0
  · rw [h, mul_zero]
  · rw [(weights i w h).1, Complex.ofReal_one, one_mul]

theorem stab_v (i : CalibratedOrbit) : Spinor.herm i.stab i.v = 0 := by
  refine Spinor.ext fun w => ?_
  rw [stab_lie, Spinor.herm_lie, Spinor.zero_apply]
  by_cases h : i.v w = 0
  · rw [h, mul_zero]
  · rw [(weights i w h).2, Complex.ofReal_zero, zero_mul]

theorem stab_ne {i : CalibratedOrbit} (h : i ≠ .regularOrbit) : i.stab ≠ 0 := by
  intro he
  have := congrArg (GaugeAlgebra.coord (.inl (0,0))) he
  cases i
  · exact h rfl
  all_goals simp [stab] at this

theorem wrong_grade : Spinor.herm plus.grade minus.v ≠ minus.v := by
  intro h
  have e : (Spinor.herm plus.grade minus.v) (.inr (0,0,1)) = minus.v (.inr (0,0,1)) := by rw [h]
  rw [grade_lie, Spinor.herm_lie] at e
  simp [coord, CalibratedOrbit.singular, Weight.eval_apply, Weight.coeff, orbitWeightAngles, Fin.sum_univ_four] at e
  apply (Complex.ofReal_ne_zero.mpr tau_pos.ne')
  linear_combination e / 2

end Yamabe.Monopole.Orbit

end

end OAI
