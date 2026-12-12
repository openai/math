module

public import OAI.NumberTheory.Transcendence.Exponential.R2.Spec
public import OAI.NumberTheory.Transcendence.Exponential.Peak.Path

import OAI.NumberTheory.Transcendence.Curves.Integrals.Systems

/-! Reduce R2 including peaks to path systems. -/

public section

namespace OAI.NumberTheory.Transcendence.Exponential.R2

open Groups Curves

theorem Archimedean.assemblyStep [CurveTopo] [Perfect] [ProGalois] [PeakPath]
    (h : PathTheorem) : Archimedean := by
  intro K _ S ι _ _ X hX
  apply h K S X
  refine RSys.Pred.generate_le ?_ tensorClosed_potentialPathGenerated _ _ _ X hX
  rintro _ _ _ _ (h | ⟨_, _, h, rfl⟩)
  · exact PathGenerated.potential (.of h)
  · exact h.potential _

end OAI.NumberTheory.Transcendence.Exponential.R2
