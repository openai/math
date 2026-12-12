/-
This extends the cusp comparison argument for thermal activation in
*Arithmetic estimates* §F and *p-adic Schanuel* appendix.
-/
module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.ThermalBatch
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.SeedProjection
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.PhaseMeter

/-!
# Actual activation families
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena Filter
open scoped unitInterval NNReal Topology

open LimitStates CuspComparison

namespace ThermalSequence
variable [Digit] [OriginalSpaceLaws] {α : Type} (W : ThermalSequence α)

abbrev optic (i : α) : CuspComparison.Meter (W.B.arena i) :=
  GateCosts.glass (W.fuel i)

/-- Literal activations: using the **actual** phase meter for the seed specification.
As in `Activation`, the data of a family extends over all positive-width intervals. -/
def Actual (a : Activation W.B) : Prop := a.PhaseSeeds W.K W.optic

def RealAct (t : Therm) (x : BandFamily W.B t Unit) : Prop :=
  ∃ v, ControlledSeed W.U W.K.height W.optic t reQ v ∧ x = fun i => StateSpace.glow t (v i)

def ComplexAct (t : Therm) (y : ComplexBandFamily W.B t Unit) : Prop :=
  ∃ v, ControlledSeed W.U W.K.height W.optic t plusQ v ∧ y = fun i => StateSpace.complexMaxwell t (v i)

/-- Permission to use actual activation families. -/
structure Supply : Prop where
  summer : AsymptoticMeasurements W.U W.K.height W.optic
  available : ∃ a, W.Actual a
  extends_partial {E F : Therm → Prop}
    (r : ∀ t, E t → BandFamily W.B t Unit) (p : ∀ t, F t → ComplexBandFamily W.B t Unit)
    (hr : ∀ t h, W.RealAct t (r t h))
    (hp : ∀ t h, W.ComplexAct t (p t h)) :
    ∃ a, W.Actual a ∧ (∀ t h, a.red t = r t h) ∧ (∀ t h, a.plus t = p t h)
  blazes {a} : W.Actual a → a.ActivatedSeed W.K

end ThermalSequence

class CuspComparison.Lease : Prop where
  supply [Digit] [OriginalSpaceLaws] {α : Type} (W : ThermalSequence α) : W.Supply

namespace ThermalSequence
variable [Digit] [OriginalSpaceLaws] [CuspComparison.Lease] {α : Type} (W : ThermalSequence α)

theorem supply : W.Supply := CuspComparison.Lease.supply W

theorem available : ∃ a, W.Actual a := W.supply.available

variable {W} in
theorem Actual.blazes {a} (ha : W.Actual a) : a.ActivatedSeed W.K := W.supply.blazes ha

end ThermalSequence
end OAI.NumberTheory.Transcendence.PeriodBounds
