module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Finish
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source.Aritheart
public import OAI.ArithmeticGeometry.Langlands.RedBounds
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocSpine
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source.Model.Registro

/-!
# Forward assembly

Generic step; separators isolate upstream closures and the major exact, sector and
pose sub-proofs from packet arithmetic and the motion character criterion.
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

open ArithmeticGeometry.Langlands FundamentalCurve

open WeightMonodromy

variable [PeriodRings] [LocalWDData] [GeoAPI] [LocalWDTheory] [RedBounds]
    [GoodPrimeTheorem] [AwayTheorem]

theorem supply [ClearPNT] : Supply := by
  intro _ _ _ _ _ h hs D d
  obtain ⟨m, hm, f⟩ := Source.germinate h hs D d
  obtain ⟨c⟩ := m.calibration
  exact ⟨_, c.valid, ⟨c.registry hm⟩, f⟩

theorem wanted_step
    [PNT.IdealTheorem] [PNT.FrobeniusDensity] [ClearPNT]
    [IndGeomAPI] [HasStaves] [LAG.SimpleEigenAPI] [HaveTower] [_root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocSpine]
    (exactInput : ExactTheorem) (slot : SlotResult) (pose : Pose.Weight)
    (stab : ∀ {B : Base} [B.Valid] (T : Tower B) [T.Valid], Pose.Stabilized T)
    {B : Base} [B.Valid] (T : Tower B) [T.Valid] [SatakeAPI T.K] [Returns T.K] : Wanted T.K := by
  refine finish ⟨supply, exactInput, slot, pose, ?_⟩
  intro C _
  obtain ⟨U, _⟩ := HaveTower.valid C
  exact ⟨inferInstance, U, inferInstance, inferInstance, inferInstance, stab U,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
