module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Intervals
public import OAI.NumberTheory.Langlands.ResolutionLift
public import OAI.NumberTheory.Langlands.FormComplete
public import OAI.NumberTheory.Langlands.Transverse.BaseStrongAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelSplit
import OAI.NumberTheory.Langlands.WireSys.ArithModel.Ample
import OAI.NumberTheory.Langlands.TransverseWire
import OAI.MeasureTheory.Langlands.LocallyCompactPolish

/-! Assembly of category interval results from wire continuation. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open MeasureTheory.Langlands

open ArithmeticIntersections Arith Transverse WireSys

variable [BaseStrongAPI]

private theorem ample (B : Base) [B.Valid] [B.R.NeutralTensor]
    {U : B.R.wires.Sub} {c : Bool} (h : (U.horiz c).Valid c) :
    (U.horiz c).Ample := by
  have mass : U.sys.mass = len B.R.N :=
    funext fun X => mass_ofCategory B.R.G (B.R.nGen X)
  apply h.ample
  rw [mass]
  exact (BaseStrongAPI.strong B).universal

omit [BaseStrongAPI] in
private theorem valid [BaseFormCompleteAPI] [Resolutions]
    (B : Base) [B.Valid] [B.R.NeutralTensor] (U : B.R.wires.Sub) (c : Bool) :
    (U.horiz c).Valid c :=
  U.horiz_valid _ (fun _ => B.formComplete)

public theorem wireIntervalAPI_of [BaseFormCompleteAPI] [Resolutions] [BasedLifts] :
    WireIntervalAPI where
  valid := valid
  inclusion B _ _ _ _ _ _ h hc :=
    Sub.exists_inclusion h hc (valid B ..) (valid B ..)
  attained B _ _ _ _ _ := (ample B (valid B ..)).attained
  classifies B _ _ _ _ _ _ _ _ _ hm _ _ _ _ _ _ _ _ _ _ _ hc :=
    (ample B (valid B ..)).classifies _ _ (fun x => hm.cut x)
      (ample B (valid B ..)) hc

public theorem intervalSplitAPI_of [WireIntervalAPI] [LevelCoverAPI]
    [LevelAttainmentAPI] [ScalarLevelAPI] [SplitLevelAPI] : IntervalSplitAPI := by
  constructor
  intro B _ _ G _ _ _ _ _ c X p hp
  have := polishSpace_of_lc G
  have : B.D.sub.sys.Attained := B.scalar_isLevel.attained
  obtain ⟨Y, q, hq, r, hr⟩ :=
    (ample B (WireIntervalAPI.valid B ..)).cocycle_to_wire hp
  obtain ⟨H, g, t, s, b, l, n, u, hn, hf, hu, h⟩ := SplitLevelAPI.split_level B Y _
    (hq.emb B.D.sub.incl) (B.D.sub.hasLabel_incl _)
  have hs (V : B.R.wires.Sub) (_ : V.sys.Attained)
      (hv : n.D.sub ≤ V) : SplitsIn B p V := by
    obtain ⟨v, rfl⟩ := (h.mono hv).exists_lift
    have hd : B.D.sub ≤ V := le_trans hn.cover.extends_scalar.1 hv
    have e : B.D.sub.incl.label q = V.incl.label ((Sub.inclusion hd).label q) :=
      Meter.ext fun _ _ => rfl
    have hs : V.sys.CanSplit Y ((Sub.inclusion hd).label q) :=
      ⟨v, V.incl.label_splits.mp (e ▸ hu)⟩
    refine ⟨WireIntervalAPI.inclusion B hd le_rfl, ?_⟩
    intro c' m hm
    exact (ample B (WireIntervalAPI.valid B ..)).split_from_wire _ m
      (fun x => hm.cut x) hq hr hs
  exact ⟨H, g, t, s, b, l, n, hn, hf, hn.cover, hs _ hn.attained le_rfl, hs⟩

end OAI.NumberTheory.Langlands.FundamentalCurve
