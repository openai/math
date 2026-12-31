module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.Strip
public import OAI.NumberTheory.Langlands.Port.PortLat
import OAI.NumberTheory.Langlands.Port.PortTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowRectangle

/-! # Transport of specialization strips -/

public section

namespace OAI.NumberTheory.Langlands.Port

open ArithmeticIntersections Arith Place

variable {R : Arith} {v : R.Place} {A B : R.Bundle}

theorem lat_strip (p : BPort A B) (s : Specialization v) [s.Good] (a b : ℝ) (X : A.Cut) :
    p.lat (s.strip a b A X) = s.strip a b B (p.cut X) := by
  obtain ⟨D,e,rfl⟩ := p.exists_mk
  erw [lat_mk, cut_mk, s.strip_tensor_zero]
  exact Lat.form_injective (s.reframe_strip a b _ _ (R.gen.iso e) (R.reframe_gen_iso e) _)

end OAI.NumberTheory.Langlands.Port
