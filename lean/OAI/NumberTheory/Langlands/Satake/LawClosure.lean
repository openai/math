module

public import OAI.NumberTheory.Langlands.SatakeLaw
import OAI.NumberTheory.Langlands.Satake.LawProof
import OAI.RepresentationTheory.Langlands.SphericalLineClosure
import OAI.NumberTheory.Langlands.HilbRepCentral

/-! Closure of the unitary Satake laws. -/

public section

namespace OAI.NumberTheory.Langlands.Satake

open RepresentationTheory.Langlands

theorem law : Law := by
  let := hasSphericalLine
  apply proveLaw
  intro n K _ _ _
  exact {
    central := fun π => π.ρ_scalar
    line := fun π _ _ hv hne hw => π.spherical_line hv hw hne
  }

end OAI.NumberTheory.Langlands.Satake
