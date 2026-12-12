module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.VisibilityBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.LocalActivation

/-! # Activations obtained from phase minimizers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena MeasureTheory Filter
open scoped unitInterval NNReal Topology

variable [Digit]

open LimitStates OAI.NumberTheory.Transcendence.Schanuel.MovingFlags CuspComparison

/-- Uniform visibility bound in the diamond. -/
def CuspComparison.bound (t : Therm) : Bond := Classical.epsilon (Radius t)

namespace Activation

variable {α : Type} {B : Batch α}
section
variable [B.VanishingBatch] (a b : Activation B) (K : LogScale B.U) (m : ∀ i, Meter (B.arena i))

/-- Provenance: invariant projections from seeds.
The data at different intervals need not be chosen compatibly. -/
structure PhaseSeeds : Prop where
  red (t : Therm) (ht : 0 < t.width) :
    ∃ v, ControlledSeed B.U K.height m t reQ v ∧ a.red t = fun i => StateSpace.glow t (v i)
  plus (t : Therm) (ht : 0 < t.width) :
    ∃ v, ControlledSeed B.U K.height m t plusQ v ∧ a.plus t = fun i => StateSpace.complexMaxwell t (v i)

/-- Provenance for *some* meter satisfying the phase laws. -/
def ActivatedSeed : Prop :=
  B.Trace K ∧ ∃ m, AsymptoticMeasurements B.U K.height m ∧ a.PhaseSeeds K m

end

variable (a b : Activation B)

/-- Reindex candidate activation data by ultrafilter map. -/
def pull {β : Type} {V : Ultrafilter β} (r : RK B.U V) : Activation (B.pull r) where
  red t i := a.red t (r.f i)
  plus t i := a.plus t (r.f i)

variable [Arena.Facts]

/-- Equality in order (fixed positive width). -/
structure Agree (t : Therm) : Prop where
  red : a.R t = b.R t
  plus : a.P t = b.P t
  minus : a.N t = b.N t

lemma Agree.rc {a b : Activation B} {t : Therm} (h : a.Agree b t) :
    a.RC t = b.RC t := by rw [RC, RC, h.red]

lemma Agree.mark [B.VanishingBatch] {a b : Activation B} {t : Therm} (h : a.Agree b t) (W : Square B t) :
    a.Mark W ↔ b.Mark W := by rw [Mark, Mark, h.plus, h.minus, h.rc]

end Activation

namespace CuspComparison

/-- Diamond laws of activations. -/
class Diamonds : Prop where
  applies [Digit] [Arena.Facts] {α : Type} {B : Batch α} [B.VanishingBatch]
    {a : Activation B} {K : LogScale B.U} (ha : a.ActivatedSeed K) :
    a.TracedActivation K CuspComparison.bound
  agree [Digit] [Arena.Facts] {α : Type} {B : Batch α} [B.VanishingBatch]
    {a b : Activation B} {K : LogScale B.U} (ha : a.ActivatedSeed K) (hb : b.ActivatedSeed K)
    {t : Therm} (hw : 0 < t.width) : a.Agree b t
  common [Digit] {α : Type} (B : Batch α) [B.VanishingBatch]
    (K : LogScale B.U) (large : ∀ i, 1 ≤ K.height i) :
    ∃ a : Activation B, ∀ {m}, AsymptoticMeasurements B.U K.height m → a.PhaseSeeds K m

end CuspComparison

namespace Activation.ActivatedSeed

variable [Diamonds] [Arena.Facts] {α : Type} {B : Batch α} [B.VanishingBatch]
variable {a b : Activation B} {K : LogScale B.U}

lemma incandescent (ha : a.ActivatedSeed K) : a.TracedActivation K CuspComparison.bound :=
  Diamonds.applies ha

lemma agree (ha : a.ActivatedSeed K) (hb : b.ActivatedSeed K) {t : Therm} (hw : 0 < t.width) :
    a.Agree b t :=
  Diamonds.agree ha hb hw

end Activation.ActivatedSeed

end OAI.NumberTheory.Transcendence.PeriodBounds
