module

public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.Normed.Group.Ultra

/-!
# Banach quotient helpers
-/

public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.PeriodAux

variable {A : Type} [NormedCommRing A]

open scoped NNReal

theorem closed_span [NormMulClass A] [CompleteSpace A] (a : A) :
    IsClosed (Ideal.span {a} : Set A) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have eqd (x y : A) : dist (a * x) (a * y) = ‖a‖ * dist x y := by
    rw [dist_eq_norm, ← mul_sub, norm_mul, dist_eq_norm]
  have hu : LipschitzWith ‖a‖₊ (a * ·) := LipschitzWith.of_dist_le_mul (fun x y => (eqd x y).le)
  have hl : AntilipschitzWith ‖a‖₊⁻¹ (a * ·) := by
    rw [antilipschitzWith_iff_le_mul_dist]
    intro x y
    rw [eqd, NNReal.coe_inv, coe_nnnorm, inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr ha)]
  have : (Ideal.span {a} : Set A) = Set.range (a * ·) := by
    ext b
    exact Ideal.mem_span_singleton.trans (exists_congr fun _ => eq_comm)
  rw [this]
  exact hl.isClosed_range hu.uniformContinuous

variable [IsUltrametricDist A] (I : Ideal A)

theorem quotient_ultra : IsUltrametricDist (A ⧸ I) := by
  constructor
  intro x y z
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨a, ha, ha'⟩ := Ideal.Quotient.norm_mk_lt (x - y) hε
  obtain ⟨b, hb, hb'⟩ := Ideal.Quotient.norm_mk_lt (y - z) hε
  have : Ideal.Quotient.mk I (a + b) = x - z := by rw [map_add, ha, hb, sub_add_sub_cancel]
  rw [← this, ← max_add_add_right]
  exact (Ideal.Quotient.norm_mk_le _ _).trans ((IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le_max ha'.le hb'.le))

end OAI.NumberTheory.Langlands.PeriodAux
