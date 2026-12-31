module

public import OAI.NumberTheory.Langlands.UCusp.Satake
public import OAI.NumberTheory.Langlands.Prime
public import OAI.NumberTheory.Langlands.ParamBasic

/-! Preliminary parameter with the right Frobenius classes (P6 ex:semisimple). -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)
  [Stabilizers K]

open _root_.Filter

def MatchesParam {n : ℕ} (π : UCusp F n) (P : Param (ZF K ι)) : Prop :=
  ∀ᶠ v in cofinite, ∀ f ∈ frobs K ι v, P.roots f = π.satake v

def Preliminary : Prop :=
  ∀ {n} [NeZero n] (π : UCusp F n), ∃ P, MatchesParam K ι π P

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward
