module
public import OAI.NumberTheory.Langlands.LatticeModifications.Storm.Prism
import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.BeaconProof

/-! Use Stereo to copy the reading. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Storm

open Stereo

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {B : Backdrop} {g : Foundry B S} [GenericKit.{0}] [VelocityKit.{0}]

theorem prism (s : g.Shop) : Prism s := by
  constructor
  intro I U ci X K M wide μ ν r a b e t c Ω p reads
  obtain ⟨_, good⟩ := a t c
  obtain ⟨_, good'⟩ := b t c
  exact Encore.copy (M := M) good (c.2.toLit.inFrame ..)
    (.of_forall fun _ => rfl) good' e reads (.of_forall fun _ => .refl _)

end OAI.NumberTheory.Langlands.LatticeModifications.Storm
