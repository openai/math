module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Accent
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.MeterLevel
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveHeat.HeatAPI

import OAI.NumberTheory.Langlands.FundamentalCurve.Pitch
import OAI.NumberTheory.Langlands.FundamentalCurve.Sow
import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.UnaryRestrict
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.LevelExtra
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Merges.Reshuffle
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.MaskRootProof

/-! Stamp. Putting together the decoration. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open Shadow Forms Standard Standard.Shape Sites TopologicalSpace

private theorem idx {k : Type} [Field k] {P : Pseudo k Timed} {U}
    (h : Indexed P U) (p) : beacon P p = U p := by
  obtain ⟨V,l,c⟩ := h.2.2.1 p
  exact ((Beacon.eq_iff ⟨_,h⟩ p _).mp
    ⟨(h.2.1 _).mpr ⟨_,rfl⟩, V,l,c,h.2.2.2.1 p V l c⟩).symm

private theorem reshuffle {k : Type} [Field k] {X : Desk k} (h : X.Studio) :
    X.D.Reshuffle X.s :=
  h.merges.reshuffle X.a X.s fun _ h' => h'

variable {B : Base} [B.R.NeutralTensor] (T : Tower B) [SecondCountableTopology T.K]
  [∀ L : T.Level, L.CompactLaws] [∀ L : T.Level, L.CoreScores]
  [T.ApertureRules] [T.Sized] [T.Fabric] [T.high.Table]

section
variable [T.low.ExtraScores] [T.low.score.Gates B.model]

public theorem properKey (i : T.IndexStage) : T.ProperKey := by
  have := Level.CoreScores.play (L := T.low)
  rintro (_|p)
  · have e : T.lowKey none = ⊥ := by
      refine le_bot_iff.mp fun x (h : (T.low.underFinite x).label = none) => False.elim ?_
      obtain ⟨p,r⟩ := x.property
      cases h.symm.trans r
    unfold lowPatch
    rw [e]
    exact (@Stage.Localizes.umarks_fracs _ _ _ _ _ _ _ _ _ _ _
      (inferInstanceAs (Scores.Play B.model T.lowScore)) _ T.low_localizes).toLaw.patch_bot.symm
  · have e : T.lowKey (some p) = ⟨_,T.low.finite_total.compactFiber p⟩ :=
      SetLike.ext (fun _ => T.low.over_finite.symm)
    unfold lowPatch
    rw [e]
    unfold IndexStage at i
    exact idx i p

end

omit [T.ApertureRules] [T.Sized] [T.Fabric] [T.high.Table] in
private theorem region (L : T.Level) [L.ExtraScores] (R : L.ground.Region) :
    B.model.CompleteWord (L.score.restrict R) ∧
    B.model.SliceBound (L.score.restrict R) ∧
    B.model.HasCoin (L.score.restrict R) := by
  have g := L.frame_good.restrict R
  exact ⟨g.completeWord, fun d x y e c =>
    L.sliceBound d x y e ((L.score.restrict_clear R).mp c), g.hasCoin⟩


variable [T.high.ExtraScores] [T.low.ExtraScores]

private theorem coupons (U : Deco.Family T.canvas.span.total) (i)
    (st : (T.zones.desk U i).Studio) : (T.zones.desk U i).Coupons := by
  cases i with
  | left => exact ⟨T.high.frame_good.completeWord, T.high.sliceBound,
      T.high.frame_good.hasCoin, reshuffle st⟩
  | mid S =>
    obtain ⟨a,b,c⟩ := region T T.high (T.high.innerRegion S)
    exact ⟨a,b,c,reshuffle st⟩
  | right =>
    obtain ⟨a,b,c⟩ := region T T.low T.low.finitePlaces
    exact ⟨a,b,c,reshuffle st⟩

public theorem choral_hymn [B.Valid] [T.Valid]
    [T.high.Running] [T.low.Running] [T.high.Supply] [T.low.Supply]
    [B.model.Pencils] [T.high.score.Gates B.model] [T.low.score.Gates B.model]
    [Forms.HaveComponent B.k] [HaveCompression] [HaveHeat]
    (hi : (T.high.score.meter B.k).Priced) (lo : (T.low.score.meter B.k).Priced)
    (i : T.IndexStage) : T.Supports ∧ T.HasHymn := by
  have k := properKey T i
  have h := T.matched i.deletion k
  have st := zone_studio (T := T) h.songbook (fun f => f)
  refine ⟨T.supports_of h, ⟨_,T.hymn_of h k ?_ hi lo (T.zone_plant hi lo h.songbook)⟩⟩
  exact T.chorded h k Stage.maskRootAPI st fun j => coupons T _ j (st j)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
