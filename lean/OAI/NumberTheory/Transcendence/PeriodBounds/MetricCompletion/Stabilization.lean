module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.RegisterLayers
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.ReplacementLaws
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.EarlyApproximation
public import OAI.NumberTheory.Transcendence.PeriodBounds.Amplification.Spectators


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Reel Supply

namespace Reel

variable {R : Type 1} [GateSystem R] [Coherent R]
variable {X : R → Type 1} [Wires X] [∀ A, MetricSpace (X A)] [IsometricGates X] [Nice X] [∀ A, Nonempty (X A)]
variable {D E : Type 1} (S : Stock X D) (P : Stock (Rep X) E)

/-- Precisely the given species, at all birth stages (up to the
specified identifications at birth, ignoring multiplicity). -/
structure StabilizedSpecies : Prop where
  profile (e : E) : ∃ d, S.isBlock P d e
  births (n : ℕ) (d : D) : ∃ e, (P.reg e).birth = n ∧ S.isBlock P d e

variable {Y : R → Type 1} [Wires Y] [∀ A, MetricSpace (Y A)] [IsometricGates Y] [Nice Y] [∀ A, Nonempty (Y A)]

/-- Compatibility for a supported model. To read, specialize to the
portrait supplied by spectator stabilization. -/
structure ModelCompatibility (P : Stock (Rep X) E) (f : WireEmbedding X Y) : Prop where
  laws : AsymptoticEquivariance f
  early : ApproximationCosts P f
  gap_eq {I : E → Type 1} {A}
      (p : Rep Y A) (t : Tray P.reg I)
      (z : Rep X (A ◇ t.reg)) :
    dist (P.arrive f.reel t z) ((P.along f.reel).base I p) =
      gap f p (t.box.patch P.pad) z

end Reel

structure StabilizationData
    {R : Type 1} [GateSystem R] [Coherent R]
    (X : R → Type 1) [Wires X] [∀ A, MetricSpace (X A)] [IsometricGates X] [Nice X] [∀ A, Nonempty (X A)]
    : Prop where
  canonical {D : Type 1} (S : Stock X D) :
    ∀ P, S.Canonical P → StabilizedSpecies S P
  roster {D E : Type 1} (S : Stock X D) (P : Stock (Rep X) E) :
    StabilizedSpecies S P → S.SpectatorStock P ∧ BirthApproximation P
  resonance {E : Type 1} (P : Stock (Rep X) E)
    {Y : R → Type 1} [Wires Y] [∀ A, MetricSpace (Y A)] [IsometricGates Y] [Nice Y] [∀ A, Nonempty (Y A)]
    (f : WireEmbedding X Y) : ModelCompatibility P f

structure Stabilization : Prop where
  active : ReplicaFields
  layers : Anchorage.ExactSelection
  audiences : Spectators
  compatibility
    {R : Type 1} [GateSystem R] [Coherent R]
    (X : R → Type 1) [Wires X] [∀ A, MetricSpace (X A)] [IsometricGates X] [Nice X] [∀ A, Nonempty (X A)] :
    StabilizationData X

end OAI.NumberTheory.Transcendence.PeriodBounds
