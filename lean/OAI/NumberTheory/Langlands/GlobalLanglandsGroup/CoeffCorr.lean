module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.CoeffDefs

/-! The bijection. -/

@[expose] public noncomputable section

open NumberField

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

variable [HasCoeff K]

structure CorrTo (N : ℕ∞) : Prop where
  simple {n : ℕ} [NeZero n] (hn : n ≤ N) (π : UCusp F n) :
    (coeff K ι π).Simple
  dim {n : ℕ} [NeZero n] (hn : n ≤ N) (π : UCusp F n) :
    (coeff K ι π).dim = n
  injective {n : ℕ} [NeZero n] (hn : n ≤ N) :
    Function.Injective (coeff K ι (n := n))
  surjective {n : ℕ} [NeZero n] (hn : n ≤ N) (x : URep.Class (ZF K ι))
    (hs : x.Simple) (hd : x.dim = n) :
    ∃ π : UCusp F n, coeff K ι π = x

class Corr : Prop where
  upTo {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) :
    CorrTo K ι ⊤

variable {K ι} in
theorem CorrTo.mono {M N : ℕ∞}
    (h : CorrTo K ι N) (le : M ≤ N) : CorrTo K ι M where
  simple hn := h.simple (hn.trans le)
  dim hn := h.dim (hn.trans le)
  injective hn := h.injective (hn.trans le)
  surjective hn := h.surjective (hn.trans le)

namespace Corr

variable [Corr K] {n : ℕ} [NeZero n]

theorem simple (π : UCusp F n) :
    (coeff K ι π).Simple :=
  (upTo (K := K) ι).simple le_top π

theorem dim (π : UCusp F n) :
    (coeff K ι π).dim = n :=
  (upTo (K := K) ι).dim le_top π

theorem injective :
    Function.Injective (coeff K ι (n := n)) :=
  (upTo (K := K) ι).injective le_top

theorem surjective (x : URep.Class (ZF K ι))
    (hs : x.Simple) (hd : x.dim = n) :
    ∃ π : UCusp F n, coeff K ι π = x :=
  (upTo (K := K) ι).surjective le_top x hs hd

end Corr
end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
