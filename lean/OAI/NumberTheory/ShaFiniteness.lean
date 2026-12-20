module

public import OAI.NumberTheory.ShaFiniteness.Statement
import OAI.NumberTheory.ShaFiniteness.Spec.Main
import OAI.NumberTheory.ShaFiniteness.Seed.Approx
import OAI.NumberTheory.ShaFiniteness.Pad.Global
import OAI.NumberTheory.ShaFiniteness.Flags.Canonical
import OAI.NumberTheory.ShaFiniteness.Flags.PodTheory
import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Pieces
import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Complete
import OAI.NumberTheory.ShaFiniteness.Bundle.TowerPortal.Pi
import OAI.NumberTheory.ShaFiniteness.Bundle.StagePortal
import OAI.NumberTheory.ShaFiniteness.Bundle.StagePortal.Construction
import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Build
import OAI.NumberTheory.ShaFiniteness.FS.Theory
import OAI.NumberTheory.ShaFiniteness.Tape.Proof
import OAI.NumberTheory.ShaFiniteness.Via.Complete
import OAI.NumberTheory.ShaFiniteness.Rebuild.Complete
import OAI.NumberTheory.ShaFiniteness.Ops.Proof
import OAI.NumberTheory.ShaFiniteness.Wear
import OAI.NumberTheory.ShaFiniteness.Initial.Curtain
import OAI.NumberTheory.ShaFiniteness.Initial.Launch
import OAI.NumberTheory.ShaFiniteness.Tensor.Theorem
import OAI.NumberTheory.ShaFiniteness.Edge.Collision
import OAI.NumberTheory.ShaFiniteness.Jets.Complete
import OAI.NumberTheory.ShaFiniteness.Arch.Proof
import OAI.NumberTheory.ShaFiniteness.Activation.Primed
import OAI.NumberTheory.ShaFiniteness.Chi.Quiet
import OAI.NumberTheory.ShaFiniteness.Activation.Proof
import OAI.NumberTheory.ShaFiniteness.Cross.Proof
import OAI.NumberTheory.ShaFiniteness.Assembly.Win
import OAI.NumberTheory.ShaFiniteness.Assembly.Top

/- This formalization adapts prior work from Mathlib and the Hecke–Weil and elliptic rank projects. -/

namespace OAI.NumberTheory.ShaFiniteness

public theorem main : MainStatement :=
  have _ := tapeTheory
  have _ := cabinetPortalTheory
  have _ := rebuildTheory
  have _ := opsTheory
  have _ := edgeCollision
  have _ := archTheory
  have _ := primerTheory
  have _ := activationTheory Jets.nonempty_matrixKit
  have _ := crossTheory
  reduceToSeed (@Seed.approx pads) Assembly.impossible

end OAI.NumberTheory.ShaFiniteness
