module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.DeformAPI
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Deform
import OAI.NumberTheory.Langlands.LatticeModifications.Tags.WittBox

/-!
# Unconditional deformation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake

theorem deformLaw : DeformLaw :=
  deformLaw_of_boxOK (fun _ => Tags.ofTag_boxOK ..)

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake
