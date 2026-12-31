module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kinematics
public import OAI.NumberTheory.Langlands.LatticeModifications.RepLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Bridge
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ordered
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Cog
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Plate.Accounting
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Opposite
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Remount
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Flow
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Plate.Nearby

namespace OAI.NumberTheory.Langlands.LatticeModifications

open FieldSetup Scope

public theorem haveKinematics [HaveRep] [HaveBridge] : HaveKinematics where
  laws l := {
    sorted := fun ht => sorted_closure l ht
    step := fun X _ _ _ => X.step_path ..
    sane := Plate.sane
    repr := Quake.path_repr
    offset := fun x => x.offset_fully
    wall := Quake.path_wall
    clock := by
      intro B ε he
      obtain ⟨δ,hδ,h⟩ := Plate.flow l B he
      exact ⟨δ,hδ,fun hx v => fun {_ _} _ _ ht hu => h hx v ht hu⟩
    near := by
      intro _ _ _ _ hx hy hh _ hd _ _ ht _ hc hf
      exact Plate.see_near hx hy hh hd ht hc hf
  }

end OAI.NumberTheory.Langlands.LatticeModifications
