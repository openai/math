module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.Warp
public import OAI.NumberTheory.Langlands.FundamentalCurve.CompactRead

/-! Compact trial covariance as a warp. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
  [L.CompactLaws] [L.WireTrialLaws] [RankQuotients.{0}]

theorem CompactPt.warp (x : L.CompactPt) (z : L.Z) :
    WinRead.Warp (z • x).read x.read (fun x => L.D.action.act z x) z.scale where
  pos := z.scale_pos
  val := by
    intros
    rw [read_val, read_val, wireTrialLen_translate]

theorem warp_evalRead (L : T.Level) [L.CompactLaws] [L.WireTrialLaws] (v e) (z : L.Z)
    (h : z • L.compactPt v e = L.compactPt v e) :
    WinRead.Warp (L.evalRead v e) (L.evalRead v e) (fun x => L.D.action.act z x) z.scale where
  pos := z.scale_pos
  val := by
    intros
    rw [L.evalRead_same, L.evalRead_same, ((L.compactPt v e).warp z).val, h]

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
