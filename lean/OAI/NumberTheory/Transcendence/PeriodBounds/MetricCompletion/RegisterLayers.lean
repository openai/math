module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.AmbientSaturation
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.HoleCosts
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.DiskInterpolation

/-!
# Register layers

Predicates in the D1 spec. A Layer here is a system of registers and
gates ready for the next step (ultralimit or replication + spectators);
includes the technical "anchorage". ExactSelection: get these
at the thermal and ultralimit steps. Also a W package in the arch
case. MaskedCompletion yields a saturation bonus.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT SurfaceMetric SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

namespace Anchorage

section

variable {R : Type 1} [GateSystem R]
variable (X : R → Type 1) [Wires X] [∀ A, MetricSpace (X A)]

structure Layer : Prop where
  coherent : Coherent R
  rig : IsometricGates X
  nice : Nice X
  nonempty : ∀ A, Nonempty (X A)
  space : ∀ A, Space (X A)
  complete : ∀ A, CompleteSpace (X A)
  ready : Nonempty (Anchorage X)

structure InterpolationLayer [∀ A, Space (X A)] [∀ A, WSpace (X A)] : Prop extends Layer X where
  wet : PreservesInterpolation X
  disk : ∀ A, DiskSpace (X A)
  pure : ∀ A, PureSpace (X A)
  sprayed : Nonempty (Spray X)

end

structure Layers [InterpolationSystem] : Prop where
  thermal {ι : Type} (C : PriceSystem ι) (S : Mask (Safe C.mood)) :
    Layer (Dome C S) ∧ (Layer (MaskedCompletion C S) ∧ Saturated (MaskedCompletion C S))
  arch {ι : Type} (b : ChargeScale ι) (s : ι → Side) (p : ∀ i, Thermal (b.t i))
      (S : Mask (Safe b.arch)) [Mask.Full S] :
    InterpolationLayer (Dome (.arch b s p) S) ∧ InterpolationLayer (MaskedCompletion (.arch b s p) S)
  lake {ι : Type} {R : ι → Type 1} [∀ i, GateSystem (R i)] (D : WireLimit R)
      (h : ∀ i, Layer (D.X i)) :
    Layer D.Lake
  lakeW {ι : Type} {R : ι → Type 1} [∀ i, GateSystem (R i)] (D : WireLimit R)
      [∀ i A, Space (D.X i A)] [∀ i A, WSpace (D.X i A)]
      (h : ∀ i, InterpolationLayer (D.X i)) :
    (∃ _ : ∀ A, WSpace (D.Lake A), D.FieldRecovery) ∧
    ∀ [_w : ∀ A, WSpace (D.Lake A)], D.FieldRecovery → InterpolationLayer D.Lake

def ExactSelection : Prop :=
  ∃ _ : InterpolationSystem, Layers

end Anchorage

end OAI.NumberTheory.Transcendence.PeriodBounds
