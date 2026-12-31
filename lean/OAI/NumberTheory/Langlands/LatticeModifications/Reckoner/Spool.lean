module

public import OAI.NumberTheory.Langlands.LatticeModifications.Reckoner.Slat.Pulley
public import OAI.NumberTheory.Langlands.GenericTensor
import OAI.NumberTheory.Langlands.GenericCylinder

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Reckoner

open CategoryTheory.Langlands

open scoped Ac


variable [GenericKit.{0}]
variable (C : Ac.{0}) [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]

private theorem rank_tensor (X Y : FG C) :
    len (FG C) (X ⊗ₒ Y) = len (FG C) X * len (FG C) Y := by
  obtain ⟨e⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure (evalLaw C)
  simp only [← genLen_scalar e, genLen_tensor]

theorem spool_spec :
    (ActionA.regular (FG C)).RotorSpec (len (FG C)) (len (FG C)) where
  coherent := ActionA.regular_coherent _
  len := rank_tensor C
  rank := {
    nonneg := (len _).nonneg
    iso := (len _).iso
    bip := (len _).bip
    tensor := rank_tensor C }
  right_exact := tRight_exact

end OAI.NumberTheory.Langlands.LatticeModifications.Reckoner
