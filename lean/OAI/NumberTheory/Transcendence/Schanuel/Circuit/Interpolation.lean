module

public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Interpolation
public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Basic

/-! Compatibility of circuits with circle interpolation. -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Schanuel.Circuit
open CAT

/-- Circuits respect W centers. -/
class PreservesInterpolation {R : Type*} [GateSystem R] (X : R → Type*) [Wires X]
    [∀ A, MetricSpace (X A)] [∀ A, WSpace (X A)] : Prop where
  wMap_run {A B : R} (g : A ⇝ B) : WMap (fun x : X A => run g x)
  wMap_pack {A B : R} : WMap₂ (fun (x : X A) (y : X B) => x ⊠ y)

end OAI.NumberTheory.Transcendence.Schanuel.Circuit
