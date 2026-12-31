module

public import OAI.NumberTheory.Langlands.LocalWD.Canonical.GeoClosure
public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Spine
public import OAI.NumberTheory.Langlands.WeightMonodromy.Spine
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Early
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Backbone.Extra
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Wanted.Guarantee
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.ClearPrime
import OAI.ArithmeticGeometry.Langlands.ZpMatRep.RedBoundsProof
import OAI.NumberTheory.Langlands.LAG.SimpleEigen
import OAI.NumberTheory.Langlands.LFieldLocal
import OAI.NumberTheory.Langlands.FinPlace.AlmostUnram
import OAI.NumberTheory.Langlands.WeightMonodromy.LT.AwayFinal
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.ForwardClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.StabilizeClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.SectorClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Payload
import OAI.NumberTheory.Langlands.GaloisReciprocity.PartingClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Steps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.ExactTheorem.ExactFinal
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.ForwardStep
import OAI.NumberTheory.Langlands.PNT.Disc
import OAI.NumberTheory.Langlands.PNT.Hecke

/-!
# Forward reciprocity spine step
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open ArithmeticGeometry.Langlands WeightMonodromy

open scoped LocalWD.Canonical Period.Canonical

theorem wanted_final [_root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Spine] [Spine] [Backbone]
    [_root_.OAI.NumberTheory.Langlands.FundamentalCurve.HaveTower] [PreSpine]
    {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid] : Wanted T.K := by
  have := PNT.discBound
  have := PNT.awayDiscBound
  have := ZpMatRep.RedBoundsProof.proved GField.unram_iff
    (fun K => FinPlace.almost_every_unram (algebraMap ℚ K))
  have := PNT.idealTheorem
  have := LAG.simpleEigenAPI
  have := Fwd.clearPNT LT.smooth_final
  have := partingAPI
  have := hasStaves
  have := returns_final T
  exact Fwd.wanted_step
    Fwd.ExactTheorem.proved Fwd.output_of_samples Fwd.Pose.weight
    (by intro _ _ U _; exact Fwd.Pose.stabilized U) T

theorem forwardSpine_final [_root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Spine] [Spine] [Backbone]
    [_root_.OAI.NumberTheory.Langlands.FundamentalCurve.HaveTower] [PreSpine] : ForwardSpine := by
  refine { forwardZero := ?_ }
  intro B _ T _
  exact (wanted_final T).weak

end OAI.NumberTheory.Langlands.GaloisReciprocity
