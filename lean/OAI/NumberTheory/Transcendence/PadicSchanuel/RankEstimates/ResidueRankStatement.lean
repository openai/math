module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.TestMeasurements
public import OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison.WeightProfiles
public import OAI.NumberTheory.Transcendence.PadicSchanuel.PolynomialContact.Statement
public import OAI.NumberTheory.Transcendence.PadicSchanuel.ArithmeticArcs.ControlledArcs
public import OAI.NumberTheory.Transcendence.PadicSchanuel.RankBounds.LayerRanks

/-!
# Statement of the residue rank estimates

From the approximation data, contact equations, and controlled arc, construct an
encoding whose residue realizations meet every filtered rank test.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates
open OAI.NumberTheory.Transcendence.Schanuel Calibration

def ResidueRankEstimates : Prop :=
  ∀ [StateSpace.Facts] {p n L : ℕ} [Fact p.Prime] {D : IntegralScale}
    {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
    (P : Packet D.clock z t tc L)
    (T : BoundedJacobianSystem D.clock P.h P.b)
    (d R : ℕ) (hd : 0 < d) (hdR : d < R)
    (H : ArithmeticArcs.ControlledArc R P T.f),
    let r := P.filteredTests T.w d R hd hdR
    ∃ g : TwoStageEncoding H.base r.encodingShape,
      ∀ (s : MeasurementStage (P.job d)) (F : Sprite g.preset s) (E : ℕ),
        r.ResidueTraceRankBounds s.K s.S (fun arc => (g.profile E F arc).act.coor)

end OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates
