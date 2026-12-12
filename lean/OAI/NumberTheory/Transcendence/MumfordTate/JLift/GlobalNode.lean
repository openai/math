module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.Strong
public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.GeoSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.J.PackageInput

/-! # Global lifting: assembly node -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift

def GlobalLiftTheory : Prop :=
  ∀ geo seed, J.PackageInput geo seed → GeometricInput geo → Every geo

end OAI.NumberTheory.Transcendence.MumfordTate.JLift
