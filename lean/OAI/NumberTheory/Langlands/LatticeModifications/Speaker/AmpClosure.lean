module

public import OAI.NumberTheory.Langlands.LatticeModifications.Speaker.Jitter
public import OAI.NumberTheory.Langlands.LatticeModifications.Tuned
import OAI.NumberTheory.Langlands.LatticeModifications.Speaker.JitterProof
import OAI.NumberTheory.Langlands.LatticeModifications.Speaker.Amplify
import OAI.NumberTheory.Langlands.LatticeModifications.CampusGain
import OAI.NumberTheory.Langlands.LatticeModifications.ShellProof.ShellClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.BT.CAT

/-!
# Speaker amplifier and fidelity
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Speaker
open EN

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {B : Backdrop}
  [GenericKit.{0}] [VelocityKit.{0}]

open _root_.Filter Compression

attribute [local instance]
  haveTrajectory ShellProof.shellAPI ShellProof.ripeAPI
  Compression.Closure.spliceAPI Compression.Closure.thermalAPI
  Compression.Closure.thermalNaturalAPI

public theorem fidelity (o : Outpost B) (l : S.Scope o.p) (y : ℕ → S.QuakeShape)
    (hv : o.vocal.Good) (hq : o.choir.Valid) :
    Fidelity o l y := by
  refine Amplifies.fidelity (amplifies (o := o) l y ?_) hv
  intro x
  filter_upwards [ample_eventually S.chassis x,
    RipeAPI.ripe_msg S.chassis o.vox.tuner] with m h r
  exact h.onAir hq r

end OAI.NumberTheory.Langlands.LatticeModifications.Speaker
