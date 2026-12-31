module

public import OAI.NumberTheory.Langlands.Prime
public import OAI.NumberTheory.Langlands.URep.Class.UOpsDefs
public import OAI.NumberTheory.Langlands.EulerData.LFuncDefs

/-! Pole input from the spectral theorem (P3). -/

@[expose] public noncomputable section

open NumberField

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

namespace Forward

open _root_.Filter

variable [Stabilizers K]

def Poles : Prop :=
  ∀ x : URep.Class (ZF K ι), ∃ D : EulerData F,
    (∀ᶠ v in cofinite, ∀ f ∈ frobs K ι v, D.roots v = x.roots f) ∧
    D.Tempered ∧ D.HasContinuation ∧ D.L.ord 1 = -(URep.Class.homDim 1 x : ℤ)

end Forward
end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
