module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.Transfer
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.CoeffCorr
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Weak
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocSM1.SM1
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocMackey.Mackey

import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.BaseProof
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.BoxProof
import OAI.NumberTheory.Langlands.Param.FamilyOps
import OAI.NumberTheory.Langlands.Param.Unitary

/-! Transfers via global coefficients. -/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun

open Isobar Param

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  [HasCoeff K] [Corr K] [HasLoc K] [LocSM1 K] [LocMackey K] [ParamCorr K]

theorem transferCoeff : TransferCoeff K where
  main := mainCoeff K
  base := baseCoeff K
  box := boxCoeff K
  unitary ι A := unitary K ι A
  pairing ι A B := (pairing_comm A B).trans (pairing_globalParam K ι B A)

include K in
theorem haveTransfer [Stabilizers K] [WeakCorr K] : Transfer where
  main := main K
  base f := base K f
  algebraic _ := FRep.Algebraic.continuous
  box _ _ _ := box K
  unitary {F} _ _ A := by
    let ι := ClosureHom.of (algebraMap ℚ F)
    rw [ParamCorr.params K ι]
    exact ⟨fun _ ↦ (A.unitary K ι).comp _, fun _ ↦ (A.unitary K ι).comp _⟩
  dim {F} _ _ A := by
    rw [ParamCorr.params K (ClosureHom.of (algebraMap ℚ F))]
    exact locFamily_compatibleDim _

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun
