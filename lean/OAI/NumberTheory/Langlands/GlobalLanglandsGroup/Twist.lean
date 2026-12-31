module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.CoeffDefs
public import OAI.NumberTheory.Langlands.AutCore
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PicardDefs
public import OAI.NumberTheory.Langlands.URep.Class.LineUnit

/-! Compatibility with unitary Hecke twist and determinant. -/

@[expose] public noncomputable section

open NumberField

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open Langlands

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

variable [HasCoeff K] [HasPicard K]

structure TwistTo (N : ℕ∞) : Prop where
  det {n : ℕ} [NeZero n] (hn : n ≤ N) (π : UCusp F n) (z : ZF K ι) :
    (coeff K ι π).det z = π.central (picardGeom K ι z)
  twist {n : ℕ} [NeZero n] (hn : n ≤ N) (π : UCusp F n) (χ : HeckeChar F) (hχ : χ.IsUnitary) :
    coeff K ι (π.twist χ hχ) = coeff K ι π *
      URep.Class.lineUnit (χ.comp (picardGeom K ι)) (fun _ ↦ hχ _)

class TwistCorr : Prop where
  upTo {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) :
    TwistTo K ι ⊤

variable {K ι} in
theorem TwistTo.mono {M N : ℕ∞}
    (h : TwistTo K ι N) (le : M ≤ N) : TwistTo K ι M where
  det hn := h.det (hn.trans le)
  twist hn := h.twist (hn.trans le)

namespace TwistCorr

variable [TwistCorr K] {n : ℕ} [NeZero n]

theorem det (π : UCusp F n) (z : ZF K ι) :
    (coeff K ι π).det z = π.central (picardGeom K ι z) :=
  (upTo (K := K) ι).det le_top π z

theorem twist (π : UCusp F n) (χ : HeckeChar F) (hχ : χ.IsUnitary) :
    coeff K ι (π.twist χ hχ) = coeff K ι π *
      URep.Class.lineUnit (χ.comp (picardGeom K ι)) (fun _ ↦ hχ _) :=
  (upTo (K := K) ι).twist le_top π χ hχ

end TwistCorr
end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
