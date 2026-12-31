module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
import OAI.NumberTheory.Langlands.HeckeLFunctions.RH
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PackedXi
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Panels.PanelsClosure

/-!
# Short route from pulse bound to the Riemann hypothesis
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

open ArithmeticIntersections

theorem riemannHypothesis_short : RiemannHypothesis := by
  obtain ⟨_, hu, _, h⟩ := Panels.pulse_bound
  have hemp : IsSparse ∅ := fun _ ↦ (hasSum_fintype _).summable
  exact riemannHypothesis_of_xi (xi_ne_of_pulseK hemp le_rfl hu fun x _ ↦ h x)

end OAI.NumberTheory.Langlands.HeckeLFunctions
