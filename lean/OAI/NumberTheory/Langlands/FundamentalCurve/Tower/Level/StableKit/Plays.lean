module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.StableKit.StableKit
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Plays
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.AccessAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.HeightAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Factory.PairingClosureFactory
import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Books
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCurve.CurveClosureBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.FormsClosureComponent

/-! Closure of placement. -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
open Forms Pairing

variable {B : Base} [B.R.NeutralTensor] [B.Valid]
    {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    [Points B.k] [Points.HeightAPI B.k] [Points.AccessAPI B.k] [HaveOmega B.k]

theorem StableKit.stackPlays {L : T.Level} [L.CompactLaws] {H : Harmonic L.ground.K}
    {m : Metering (L.kit H)} (h : L.StableKit m) (o) :
    StackPlays m o := by
  let := HaveCurve.proved
  let := haveComponent B.k
  let := Factory.spine (T := T)
  let := CanServe.proved B.k
  let := Library.proved B.k
  have w := Factory.make h
  have s := CanServe.stack w (@singleRules _ _ _ _ L inferInstance inferInstance) o
  exact ⟨w.localizes,s,Library.stack s⟩

theorem StableKit.curvePlays [(full (T := T)).CompactLaws]
    {H : Harmonic (full (T := T)).ground.K}
    {m : Metering ((full (T := T)).kit H)} (h : (full (T := T)).StableKit m) (o) :
    CurvePlays m o := by
  let := HaveCurve.proved
  let := haveComponent B.k
  let := Factory.spine (T := T)
  let := CanServe.proved B.k
  let := Library.proved B.k
  have w := Factory.make h
  have c := CanServe.curve w (@curveRules _ _ _ _ (full (T := T)) inferInstance inferInstance) o
  have s := h.stackPlays o
  exact ⟨s,c,Library.curve c,Library.leaves s.stack c⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
