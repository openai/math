module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.PathExtension

/-!
# Provenance of path representatives

For the construction reading *Arithmetic estimates* L17562.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates

open Filter Topology
open LimitStates OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open Vec

/-- Entire line. -/
def runway : Runway := ⟨Set.univ, Set.ordConnected_univ, trivial, trivial⟩

/-- Path is the slice of realizing representatives for a bi-infinite
path in 𝒫 through the seed. -/
def InSitu [Digit] {α : Type} {B : Batch α} [B.VanishingBatch] (o : Oven B)
    (P : PairGauge) (a : Activation B) (c : Core) (x : ℤ → ComplexBandFamily B c.t Unit) : Prop :=
  ∃ p : Cabin o, p.Exact ∧ ∃ (v : runway.s → p.P) (y : runway.s → Stick B),
    p.Realizes P stride y v ∧ p.Anchored a runway v ∧
    x = fun j => c.slice (y ⟨j,trivial⟩)

class Quarry : Prop where
  supply [Digit] [Arena.Facts] (b₀ : Bond) : ∀ᶠ C in atTop,
    ∃ b : Bond, ∃ r : ℝ, 0 ≤ r ∧
      ∀ {P : PairGauge} (_ : Matches P)
        {d : Therm → Bond} (_ : d Therm.unit = b₀)
        {α : Type} (B : Batch α) [B.VanishingBatch] [∀ i, (B.arena i).Spry]
        (K : LogScale B.U)
        (a : Activation B) (_ : a.TracedActivation K d)
        (R : SurfaceMetric.LevelThreeModel) (_ : a.Theta K R.p),
      let o := Oven.mk K C
      o.Ready a ∧ ∀ c : Core,
        (∃ x, InSitu o P a c x) ∧
        ∀ x, InSitu o P a c x → Grid.Path P K (a.N c.t) (a.P c.t) b r x

end OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates
