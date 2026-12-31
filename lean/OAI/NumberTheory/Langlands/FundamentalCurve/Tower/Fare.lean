module

public import OAI.NumberTheory.Langlands.FundamentalCurve.RecoveryTicket
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.AnySolo
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Retained
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalClosure
public import OAI.NumberTheory.Langlands.FundamentalCurve.OffLaw.OffTraceLaw
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCurve.CurveClosureBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.OffTraceClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Readback
import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.CalibersProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.FormsClosureLanguage
import OAI.NumberTheory.Langlands.FundamentalCurve.Cover

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ED Forms Recovery HeckeLFunctions.Lift
open scoped ED.Standard Forms.Actual

attribute [local instance] enoughLocal HaveCurve.proved
attribute [local instance] recGalCompact recStabilizers

attribute [local instance] haveReadback haveComponent haveOmega Setup.HaveCalipers.proved

theorem fare {B : Base} [B.Valid] [B.R.NeutralTensor] [Algebra K0 B.k]
    (T : Tower B) [T.Valid] :
    let L : T.Level := Level.full
    Pass T.recDeck L.onStack T.harmonic L.numbered L.divDeg ∧
    Pass T.overDeck L.line T.harmonic L.numbered L.divDeg ∧
    OffLaw T.harmonic.toHilbRep ∧ PicardFinite T.K := by
  obtain ⟨x, c⟩ := T.pass (HaveUnarySimple.proved B T) (HaveOverSimple.proved B T)
    T.harmonic (Level.full (T:=T)).numbered (Level.full.xSolo_any _) (Level.cSolo_any _)
  exact ⟨x, c, T.harmonic_offLaw, inferInstance⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
