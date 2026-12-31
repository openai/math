module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.RestorePhase
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.WspLaws.WspEval
public import OAI.NumberTheory.Langlands.OrbitsRestrict
public import OAI.NumberTheory.Langlands.LevelActionAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action.SampleAction

/-! Putting together restoration and degree-one law proofs. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections Jet Level _root_.MeasureTheory

variable {B : Base} [B.Valid] (T : Tower B) [T.Valid] (q : LieQuotient T.K)

theorem tracksCore [B.R.Ambient] [Arith.HaveCanSpec] [HaveLieSpectrum] [EvalGapKit]
    [SingleLevelActionAPI] [(lie q).CompactLaws] : T.TracksCore q := by
  have h := Valid.level q
  have act := h.sampleAction
  have wsp := (HaveLieSpectrum.structureLie h).toWspLaws
  intro p e z
  rw [← tanStab_iff_coreStab _ (lie q).D (fun _ => act.D_mem)
    (fun _ x _ z => act.D_eval z x)]
  rw [← CompactPt.pt_injective.eq_iff, CompactPt.pt_smul]
  have : (B.P.spec p).Good := inferInstanceAs (B.prime p).canSpec.Good
  exact wsp.tanStab_iff (B.P.spec p) (e := e) (point_compactPt (L := lie q) (some p) e).symm _

variable [HaveSpectrum] [HaveCompact] [HaveStabilizers]

theorem liftsStab : T.LiftsStab := by
  intro q p e z
  have h := (lie q).le_full
  erw [← restrict_compactPt h]
  constructor
  · intro he
    obtain ⟨y,rfl,hy⟩ := (quotientPoints h).stabilizer _ (congrArg CompactPt.pt he)
    exact ⟨y, CompactPt.pt_injective hy,rfl⟩
  · rintro ⟨y, hy : y • (full : T.Level).compactPt (some p) e = _, rfl⟩
    exact (restrictCompactPt_smul h _ _).symm.trans (congrArg _ hy)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
