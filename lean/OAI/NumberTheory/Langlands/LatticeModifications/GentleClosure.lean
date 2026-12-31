module

public import OAI.NumberTheory.Langlands.LatticeModifications.GentleAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Station.GentleLyre
import OAI.NumberTheory.Langlands.LatticeModifications.SoftWarpProof
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.ShellProof.ShellClosure
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Campus.Close.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Rigorous.LyreClosure

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

theorem gentleAPI : GentleAPI := by
  let := Compression.Closure.realAPI
  let := Compression.Closure.readAPI
  let := ShellProof.shellAPI
  let := haveTrajectory
  let := haveLocale
  let := Campus.Close.feedbackKit
  let := mkSoftWarp
  constructor
  intros
  rename_i rig has q valid
  exact Station.gentle_of_lyre (rig.lyre _) rig has q valid

end OAI.NumberTheory.Langlands.LatticeModifications
