module

public import OAI.NumberTheory.Langlands.LatticeModifications.VitalAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Audible
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Kindle
import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Torch
import OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice.License.Licensed

/-! # Climate activation -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Campaign

open Wall Scene Sampling Filter _root_.Topology Gale

universe u

public theorem vitalProof [MatchAPI] [TuningAPI] [RippleAPI.{u}] [BeaconAPI.{u}]
    [HaveTrajectory] [ShellAPI] (chord : BallChordAPI) :
    VitalAPI.{u} where
  vital := by
    intro _ _ _ K R F _ _ S p l tent T f rig issues cycl wind
      I U _ y r C _ _ _ _ _ _ _ _ _ D has v P A valid hc
    have tre (thick : v.Thick) :
        Treasurer r A v ((r.capsule D (f.gears S.chassis) P A).dialTone hc v) := by
      choose q hq eq using fun i => rig.member (has i)
      have : ∀ i, Subsingleton (Eval (C i)) := fun i => (hq i).scalar
      have eq : (fun i => (q i).vox) = D := funext eq
      subst D
      exact (issues r q v hq thick P).treasurer valid
    have aud := Capsule.audible v hc
      (Station.chimes D _ P valid (Eventually.of_forall fun i => (rig.consistent (has i)).choir))
      (cycl U D has r A valid P)
    exact ⟨fun w => aud.hot (tre (Skyfall.thick_lim w one_pos)) chord w,
      fun w => aud.uncapped (tre (Skyfall.thick_top w)) chord wind w⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Campaign
