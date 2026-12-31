module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Analytic
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.RankOne

/-! Specialize Ze to the standard function. -/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [Stabilizers K] [FullLocal K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}

variable [HasCoeff K] [HasPicard K] [WeakCorr K] [TwistCorr K]

theorem Ze.standard (h : Ze K ι) (A : Isobar F) :
    ZeLaw A.standardData A.standardEps (A.coeff K ι) := by
  have z := h.isobar A (.of (UCusp.trivial F))
  rw [Isobar.coeff_of, coeff_trivial, mul_one] at z
  exact z

theorem Ze.standard_cusp (h : Ze K ι) {n : ℕ} [NeZero n] (π : UCusp F n) :
    CuspZeLaw (π.pair (UCusp.trivial F)) (π.pairRootNumber (UCusp.trivial F))
      (coeff K ι π) := by
  have z := h.cusp π (UCusp.trivial F)
  rwa [coeff_trivial, mul_one] at z

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
