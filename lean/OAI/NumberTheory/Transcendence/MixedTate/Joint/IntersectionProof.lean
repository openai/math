module

public import OAI.NumberTheory.Transcendence.MixedTate.Joint.Intersection
public import OAI.NumberTheory.Transcendence.MixedTate.PeriodTheorem

/-!
# Intersection of systems
-/

namespace OAI.NumberTheory.Transcendence.MixedTate

open Groups RSys

public theorem IntersectionTheorem.assemblyStep [GenerationByKernel.{0}]
    (h : JointAmbient) : IntersectionTheorem := by
  intro _ _ _ _ _ _ _ _ ha ht hta htt _ _ _ _ hj
  exact (JointPackage.jointCase h ha ht hta htt).intersection hj

end OAI.NumberTheory.Transcendence.MixedTate
