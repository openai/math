module

public import OAI.NumberTheory.Langlands.SphericalClassification
import OAI.NumberTheory.Langlands.Satake.SphericalProof
import OAI.RepresentationTheory.Langlands.NonarchAdmissibilityClosure
import OAI.NumberTheory.Langlands.BZ.ClassificationClosure
import OAI.NumberTheory.Langlands.BZ.SphericalTheoryClosure

public section
namespace OAI.NumberTheory.Langlands.Satake

theorem classify : Classify := by
  refine ⟨fun K _ _ _ => ?_⟩
  have h := RepresentationTheory.Langlands.hasNonarchAdmissibility
  have c := BZ.classification K
  have t := BZ.sphericalTheory K
  exact classification HilbDual.sm_irred

end OAI.NumberTheory.Langlands.Satake
