module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.CoeffDefs
public import OAI.NumberTheory.Langlands.AutCore
public import OAI.NumberTheory.Langlands.UCusp.Satake
public import OAI.NumberTheory.Langlands.Prime
public import OAI.NumberTheory.Langlands.URep.Class.UOpsDefs

/-! Weak matching along Frobenius placements. -/

@[expose] public noncomputable section

open NumberField

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

open _root_.Filter

variable [HasCoeff K] [Stabilizers K]

structure WeakCorrTo (N : ℕ∞) : Prop where
  simple {n : ℕ} [NeZero n] (hn : n ≤ N) (π : UCusp F n) :
    (coeff K ι π).Simple
  dim {n : ℕ} [NeZero n] (hn : n ≤ N) (π : UCusp F n) :
    (coeff K ι π).dim = n
  dual {n : ℕ} [NeZero n] (hn : n ≤ N) (π : UCusp F n) :
    coeff K ι π.dual = (coeff K ι π).dual
  satake {n : ℕ} [NeZero n] (hn : n ≤ N) (π : UCusp F n) :
    ∀ᶠ v in cofinite, ∀ f ∈ frobs K ι v,
      (coeff K ι π).roots f⁻¹ = π.satake v

class WeakCorr : Prop where
  upTo {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) :
    WeakCorrTo K ι ⊤

variable {K ι} in
theorem WeakCorrTo.mono {M N : ℕ∞}
    (h : WeakCorrTo K ι N) (le : M ≤ N) : WeakCorrTo K ι M where
  simple hn := h.simple (hn.trans le)
  dim hn := h.dim (hn.trans le)
  dual hn := h.dual (hn.trans le)
  satake hn := h.satake (hn.trans le)

namespace WeakCorr

variable [WeakCorr K] {n : ℕ} [NeZero n]

theorem simple (π : UCusp F n) :
    (coeff K ι π).Simple :=
  (upTo (K := K) ι).simple le_top π

theorem dim (π : UCusp F n) :
    (coeff K ι π).dim = n :=
  (upTo (K := K) ι).dim le_top π

theorem dual (π : UCusp F n) :
    coeff K ι π.dual = (coeff K ι π).dual :=
  (upTo (K := K) ι).dual le_top π

theorem satake (π : UCusp F n) :
    ∀ᶠ v in cofinite, ∀ f ∈ frobs K ι v,
      (coeff K ι π).roots f⁻¹ = π.satake v :=
  (upTo (K := K) ι).satake le_top π

end WeakCorr
end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
