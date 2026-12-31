module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.ParamCorr
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Ops

/-! Multiplicity readout. -/

@[expose] public noncomputable section

open NumberField

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

variable [HasCoeff K] {K ι}

/-- Identification of an isobar by a parameter, including multiplicity readout. -/
structure Isobar.HasCoefficient (I : Isobar F) (V : Param (ZF K ι)) : Prop where
  eq : I.globalParam K ι = V
  rank : I.rank = V.dim
  mult (p : TotalCusp F) : I.mult p = (_root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.coeff K ι p.cusp).toParam.homDim V
  cuspidal : I.Cuspidal ↔ V.Simple

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
