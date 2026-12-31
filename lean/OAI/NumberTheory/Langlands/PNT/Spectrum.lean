module

public import OAI.NumberTheory.Langlands.PNT.PNTEuler
public import OAI.NumberTheory.Langlands.EulerData.AnalyticAPI

/-! Sharp PNT from the analytic law of the P3 spectrum. -/

public section

namespace OAI.NumberTheory.Langlands.PNT
open EulerData

variable {F : Type} [Field F] [NumberField F] {D : EulerData F} {m b : ℝ → ℕ}

lemma admissible_of_analyticLaw (ht : D.Tempered)
    (ha : D.AnalyticLaw (signedSpectrum m b)) (hb : ∀ t, t ≠ 0 → b t = 0) :
    Admissible D (b 0) := by
  refine ⟨ht, ha.continuation, ha.fe, ha.order, ?_, ?_⟩
  · simp only [ha.ord, signedSpectrum]
    intro z h
    split at h
    · omega
    split at h
    · rename_i hz
      have hi : z.im = 0 := by
        by_contra hne
        rw [hb _ (neg_ne_zero.mpr hne)] at h
        simp at h
      exact hz.imp (fun e => Complex.ext e hi) (fun e => Complex.ext e hi)
    · exact absurd h (lt_irrefl _)
  · rw [ha.ord]
    norm_num [signedSpectrum]

lemma onLine_of_analyticLaw (ha : D.AnalyticLaw (signedSpectrum m b)) :
    OnLine D := by
  intro z hz
  by_contra h
  rw [ha.ord, signedSpectrum, ite_eq_right h] at hz
  split at hz <;> omega

lemma sharp_of_analyticLaw [EulerPNT] (ht : D.Tempered)
    (ha : D.AnalyticLaw (signedSpectrum m b)) (hb : ∀ t, t ≠ 0 → b t = 0) :
    HasSharpPNT (ideals F) (primeCoeff D) (b 0 : ℂ) :=
  EulerPNT.sharp (admissible_of_analyticLaw ht ha hb) (onLine_of_analyticLaw ha)

end OAI.NumberTheory.Langlands.PNT
