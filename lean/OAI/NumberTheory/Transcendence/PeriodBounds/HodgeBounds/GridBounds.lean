module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Deposit
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.StepComparison

/-!
# Grid interface (H archimedean estimates)

*Arithmetic estimates* H calibrated square/marker. The hypotheses we use on
the selected grid; frame display accompanying estimates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open Arena LimitStates OAI.NumberTheory.Transcendence.Schanuel MovingFlags Filter

variable [Digit] [Arena.Facts] {α : Type} {B : Batch α} {t : Therm}

def GridBounds (k : LogScale B.U) (N : ℕ) (W : Square B t) : Prop :=
  (∃ speed, Grid.Core Vec.gauge k N speed W) ∧ (W.node (0,0)).StepAt 0

variable {T : Type} [TopologicalSpace T] {P : MarkedLines T}
    {I : Type} [Fintype I] [DecidableEq I] {b : MarkedBlock P I}

/-- Accompanying profile display,
at all markings, allowing varying points, for the weight-zero assignments. -/
structure ArchChart.Stamped (E : ArchChart b) (W : Square B t) : Prop where
  good (x : α → P.Y) : BandFamily.Good (fun j => E.cp W j (x j))
  frame : ∀ᶠ j in B.U, ∀ x : P.Y, ∀ q g, OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame (E.B x) (E.F x) q g →
    E.cp W j x = (StateSpace.cfamily (Vec.line W j 0 ∘ q)).wire g
  shows (x : α → P.Y) q g
    (hf : ∀ᶠ j in B.U, OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame (E.B (x j)) (E.F (x j)) q (g j)) :
    BandFamily.Shows (fun j => E.cp W j (x j)) ((FullBand.cfamily fun i => W.node (q i,0-q i)).wire g)

/-- Standard positive square input leads to these profiles. -/
def Coat : Prop :=
  ∀ [Digit] [Arena.Facts] {α : Type} {B : Batch α} [B.VanishingBatch] [∀ j, (B.arena j).Spry]
    {k : LogScale B.U} {N : ℕ} {t : Therm} {W : Square B t} (_ : GridBounds k N W)
    {T : Type} [TopologicalSpace T] {P : MarkedLines T}
    {I : Type} [Fintype I] [DecidableEq I] {b : MarkedBlock P I} {E : ArchChart b}
    (_ : E.Plays N), E.Stamped W

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
