module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.MatrixGates
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Complex
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Action

/-!
# Integral wire action on a common band

Adapter using the real-label convention of `StateSpace`, wire contragredience
and the integral label-action law.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds
open Matrix OAI.NumberTheory.Transcendence.Schanuel.Circuit

variable {I : Type}

lemma realify_int (m : Matrix I I ℤ) :
    realify (m.map Int.cast) = (DigitWindows.dbl m).map Int.cast := by
  ext ⟨_, _ | _⟩ ⟨_, _ | _⟩ <;> simp [realify, DigitWindows.dbl_apply]

namespace StateSpace

variable [Fintype I] [DecidableEq I]

lemma realify_contra (g : GL I ℤ) :
    realify (g.val.map (Int.cast : ℤ → ℂ))⁻¹ᵀ =
      (DigitWindows.dbl (g⁻¹).valᵀ).map Int.cast := by
  rw [← realify_int]
  congr 1
  congr 1
  exact inv_eq_left_inv (GeneralLinearGroup.map (Int.castRingHom ℂ) g).inv_mul

variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} [ContragredientLaw] [IntegerLaw]

lemma restrict_wire_int (x : ComplexState A t I) (g : GL I ℤ) (K : Region) :
    (x.wire (g.val.map Int.cast)).restrict (K.all _) =
      run (DigitWindows.ccontra (Word K) g) (x.restrict (K.all _)) := by
  have h : IsUnit (DigitWindows.dbl (g⁻¹).valᵀ).det :=
    (isUnit_iff_isUnit_det _).mp (DigitWindows.dblGL (Groups.glDual g)).isUnit
  rw [wire_eq_label, label, realify_contra, restrict_int h]
  have e : (K.aut h).toEquiv = DigitWindows.ccontra (Word K) g := by
    refine Equiv.ext fun y => ?_
    have d := DigitWindows.ccontra_copZ K g y
    rw [DigitWindows.copZ, DigitWindows.opZ_region] at d
    exact d.symm
  rw [e]
  rfl

end StateSpace
end OAI.NumberTheory.Transcendence.PeriodBounds
