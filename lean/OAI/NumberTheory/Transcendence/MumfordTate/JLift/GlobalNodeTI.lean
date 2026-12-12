module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.StrongTI
public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.GlobalNode

/-! # Global lifting: stronger interface -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift

def GlobalLiftTheoryTI : Prop :=
  ∀ geo seed, J.PackageInput geo seed → GeometricInput geo → EveryTI geo

theorem GlobalLiftTheory.assemblyStep : GlobalLiftTheoryTI → GlobalLiftTheory := by
  intro t geo seed d u _ _ _ _ _ X hx r hr
  obtain ⟨L,hL,h,-,h'⟩ := t geo seed d u X hx r hr
  exact ⟨L,hL,h,h'⟩

end OAI.NumberTheory.Transcendence.MumfordTate.JLift
