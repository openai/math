module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shake
public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
import OAI.NumberTheory.Langlands.LatticeModifications.Tremolo.Sonority
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.ShellProof.ShellClosure
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Speaker.AmpClosure

/-!
# Outpost at Physical
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {B : Backdrop}
  [GenericKit.{0}] [VelocityKit.{0}]

theorem Outpost.shakes (o : Outpost B) (l : S.Scope o.p) (hv : o.vocal.Good)
    (hq : o.choir.Valid) : o.Shakes l := by
  have := haveTrajectory
  have := Compression.Closure.readAPI
  have := Compression.Closure.realAPI
  have := ShellProof.shellAPI
  have : Tremolo.Restore := ⟨fun h => h.y⟩
  intro _ _ _ _ _ _ _ _ _
  exact Tremolo.sonority hq (fun y => Speaker.fidelity o l y hv hq)

end OAI.NumberTheory.Langlands.LatticeModifications
