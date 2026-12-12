module

public import OAI.NumberTheory.Vojta.Unbounded.Four.Plane.Projection
public import OAI.NumberTheory.Vojta.Unbounded.Four.FunctionField.Places

/-!
# The plane curve function field is a curve field
-/

public section
namespace OAI.NumberTheory.Vojta.Unbounded.Four.Curve

instance (s : Curve) : IsCurve s.Fn where
  exists_nonconstant_finite := by
    obtain ⟨a, hd⟩ := s.generic_shear_degree.exists
    refine ⟨proj a s.χ, ?_, FiniteDimensional.of_finrank_pos ?_⟩
    · rintro ⟨b, hb⟩
      exact (transcendental_proj hd) (hb ▸ isAlgebraic_algebraMap _)
    · rw [finrank_proj hd]
      exact s.m_pos

end OAI.NumberTheory.Vojta.Unbounded.Four.Curve
