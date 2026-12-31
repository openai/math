module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Dedekind
public import OAI.NumberTheory.Langlands.HeckeChar.Specialize

/-!
# Dedekind zeta zeros
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.zeta

open _root_.NumberField InfinitePlace EulerData
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {m : ℝ → ℕ}
  (h : (zeta K).AnalyticLaw (signedSpectrum m (1 : HeckeChar K).pure))

private theorem pos : 0 < trivialOrder K 0 := by
  have r := Fintype.card_pos (α := InfinitePlace K)
  rw [card_eq_nrRealPlaces_add_nrComplexPlaces] at r
  rw [trivialOrder, ite_eq_left ⟨0, by simp⟩]
  exact Nat.add_pos_left r _

private theorem noCorrection {s : ℂ} (hs : ¬∃ n : ℕ, s = -n) : trivialOrder K s = 0 := by
  rw [trivialOrder, ite_eq_right, ite_eq_right, add_zero]
  · rintro ⟨n,e⟩
    apply hs
    refine ⟨2*n+1, ?_⟩
    push_cast
    linear_combination e
  · rintro ⟨n,e⟩
    exact hs ⟨2*n,by push_cast; exact e⟩

include h

lemma analytic : AnalyticOnNhd ℂ (zeta K).L {1}ᶜ := by
  intro s hs
  rw [← MerUnits.ord_nonneg_iff, ord_L, h.ord, signedSpectrum, HeckeChar.pure_one]
  change s ≠ 1 at hs
  split_ifs with _ hz hi <;> try omega
  rw [neg_eq_zero] at hi
  rcases hz with hr|hr
  · have : s = 0 := Complex.ext hr hi
    rw [this]
    have := pos (K := K)
    omega
  · exact (hs (Complex.ext hr hi)).elim

lemma zeros {s : ℂ} (hs : s ≠ 1) (hn : ¬∃ n : ℕ, s = -n)
    (hz : (zeta K).L s = 0) : s.re = 1/2 := by
  apply h.grh.zeros
  have p : 0 < (zeta K).L.ord s := lt_of_le_of_ne
    ((MerUnits.ord_nonneg_iff _ _).mpr (analytic h s hs))
    (fun e => (MerUnits.ord_eq_zero_iff _ _).mp e.symm hz)
  simpa [ord_L, noCorrection hn] using p

end OAI.NumberTheory.Langlands.HeckeLFunctions.zeta
