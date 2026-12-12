module

public import OAI.NumberTheory.Transcendence.MixedTate.OneVelocity
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Arch

/-! Interfaces for genericity and velocities. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate

open Groups MumfordTate

def OneGeometric : Prop := IsOneMotivic ≤ HGeometric

class GeometricGeneric : Prop where
  over {K : IntermediateField ℚ ℂ} (h : K ≤ qbar) :
    (ArchGeometric K).IsHGeneric id

lemma geometric_generic [GeometricGeneric] : HGeometric.IsHGeneric id :=
  GeometricGeneric.over le_rfl

theorem OneGeneric.assemblyStep [GeometricGeneric] (h : OneGeometric) : OneGeneric :=
  { alg := le_rfl
    sum x y := IsOneMotivic.tensorClosed.sum x y
    generic hx := geometric_generic.generic (h _ _ _ _ hx)
    exhausts hx := geometric_generic.exhausts (h _ _ _ _ hx) }

def ShortF1 : Prop := F1 ≤ shortField HGeometric

theorem ShortF1.assemblyStep [RealizationTheory] (h : OneGeometric) : ShortF1 :=
  F1_le_shortField h

end OAI.NumberTheory.Transcendence.MixedTate
