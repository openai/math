module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Analytic
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Weak
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.CoeffCorr

import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Isobar.Properties
import OAI.NumberTheory.Langlands.URep.Class.GlobalLanglandsGroupTimeMult
import OAI.NumberTheory.Langlands.URep.Class.Terms

/-! P6 fun:adjunction, analytic identity. -/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [Stabilizers K] [FullLocal K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  [HasCoeff K] [Corr K] [WeakCorr K]

open URep.Class

theorem pairingOrder (h : Ze K ι) : PairingOrder F where
  continuation A B := (h.isobar A B).continuation
  ord A B := by
    have z := h.isobar A B.dual
    obtain ⟨m, hm⟩ := z.exists_spectrum
    rw [z.divisor m hm, Isobar.coeff_dual, Isobar.pairing_eq K ι]
    norm_num [EulerData.signedSpectrum, timeMult_at_zero, homDim_mul_right]

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun
