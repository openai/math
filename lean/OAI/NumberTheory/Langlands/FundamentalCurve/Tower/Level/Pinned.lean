module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.UnaryFC
public import OAI.NumberTheory.Langlands.FundamentalCurve.Product.Solo.ProductForms
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Recovery
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.AccessAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Plaque
import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.ServiceFolio
import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.CanRateProof

/-! At the stack chart our section comparison agrees with the
stable-space recovery comparison there. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open HeckeLFunctions

open Forms Pairing Global

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]
    {L : T.Level} [L.CompactLaws] [Points B.k] {H : Harmonic L.ground.K}
    {m : Metering (L.kit H)} {o : L.ground.Retained}

abbrev xDesk (L : T.Level) [L.CompactLaws] (H : Harmonic L.ground.K) (o : L.ground.Retained) :=
  (L.kit H).desk ((L.game.xSetup L.score o).dec (L.game.origin _))

variable [Points.HeightAPI B.k] [Points.AccessAPI B.k] [HaveOmega B.k] [RatPSD.StepAction]
    [(L.xDesk H o).meter.HasSt (L.xDesk H o).D] [(L.xDesk H o).Working]

theorem StackFC.forms_log (s : L.StackFC m o) {i} (hi : m.ModelsStable i)
    (h : ScalarRecovers (L.xDesk H o).move (L.xDesk H o).proj) (feat : (L.xDesk H o).Features)
    (x : H) :
    (s.solo.forms x).app (L.game.origin _) = Desk.Recover.log h (i.symm x) := by
  have hv := s.plays.stack.enabled.valid.recovers hi h feat
  let := canRate B.k
  exact s.plays.stack.folio.small.rated.engraving
    (s.plays.stackBook.verse.engraves (Legs.once ℂ x)) (hv.engraves _)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
