module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Definition
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.OrbitMeasurements
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.ThermalBatch

/-!
# Rank-two transport

Statements for *Arithmetic estimates* Lemma G.10.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.RankTwoMonodromy

open LimitStates Filter

/-- Lemma G.10: after canonical restriction to a common band, in macroscopic
order one node agrees with an anchor iff the other does. -/
def Transport : Prop :=
  ∀ [OriginalSpaceLaws] [Digit] {α : Type} (Z : ThermalSequence α) {P}, Vec.Matches P →
  ∀ {t} (x y : ComplexBandFamily Z.B t Unit), x.Good → y.Good →
    (∃ c, (x.asPair y).Speed Z.K c) →
    P.LowCost Z.K x y →
  ∀ J : α → Region, (∃ C, ∀ᶠ i in Z.U, ((J i).len : ℝ) ≤ C * Real.log (Z.K.height i)) →
  ∀ s, s = t.l ∨ s = t.u →
    let x' := x.restrict (fun i => (J i).all _)
    let y' := y.restrict (fun i => (J i).all _)
    let c := Raw.anchor Z.B (fun i => Labels ((J i).all (Unit × Bool))) s
    x'.Live ∧ y'.Live ∧ c.Live ∧ (x'.Tie c ↔ y'.Tie c)

def GridTransport : Prop :=
  ∀ [OriginalSpaceLaws] [Arena.Facts] [Digit] {α : Type} (Z : ThermalSequence α) {P}, Vec.Matches P →
    Grid.RankTwo Z.B P Z.K

end OAI.NumberTheory.Transcendence.PeriodBounds.RankTwoMonodromy
