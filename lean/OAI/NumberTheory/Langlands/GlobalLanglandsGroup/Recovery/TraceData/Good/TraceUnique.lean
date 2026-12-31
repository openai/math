module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Recovery.TraceData.TraceFourier
public import OAI.NumberTheory.Langlands.Explicit.Uniqueness.UniquenessAPI
import OAI.NumberTheory.Langlands.ExplicitBasic
import OAI.NumberTheory.Langlands.Explicit.Spectral
import OAI.NumberTheory.Langlands.ExplicitData.TraceExt
import OAI.NumberTheory.Langlands.PrimeCoeff
import OAI.NumberTheory.Langlands.PrimeSummable

/-! Compare a recovery candidate to an analytic one, by first-trace uniqueness. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Recovery.TraceData

open Complex MeasureTheory
open scoped SchwartzMap ContDiff ComplexConjugate

open Explicit Filter

variable {D D' : TraceData} {d : ℕ}

namespace Good
variable (h : D.Good d)
include h

theorem convergence : D.Convergence where
  primes _ hc := D.datum.summable_primeTerm hc
  digamma f _ hm := integrable_digamma f (h.re _ hm)
  mass f := by
    obtain ⟨n,hn⟩ := h.tempered
    have bound := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (n,0)) le_rfl le_rfl f
    simp at bound
    obtain ⟨C,hC⟩ : ∃ C, ∀ t, (1+|t|)^n * ‖f t‖ ≤ C := ⟨_,bound⟩
    refine (hn.mul_right C).of_norm_bounded (fun t => ?_)
    rw [massTest, norm_mul, div_mul_eq_mul_div, le_div_iff₀' (by positivity), mul_left_comm]
    gcongr
    exact hC t

private lemma spec : SpectralWeight (fun t => D.mass t) := h.tempered

variable {f : ℝ → ℂ}

private lemma symm (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (spectralTerm (fun t => D.mass t) f).re = (-D.datum.trace f).re := by
  let g t := conj (f (-t))
  have hg : ContDiff ℝ ∞ g := conjCLE.contDiff.comp (hf.comp contDiff_id.neg)
  have hd := (isTraceTest_of_smooth hf hc).conj_neg.compact
  have HS : spectralTerm (fun t => D.mass t) g = conj (spectralTerm (fun t => D.mass t) f) := by
    simp [g, spectralTerm, angFT_reflect, conj_tsum]
  have hfg : (fun t => conj (f (-t) + g (-t))) = (fun t => f t + g t) := by
    funext t; simp [g, add_comm]
  have eq := (formula_iff_real D h.re).mp h.formula _ (hf.add hg) (hc.add hd) hfg
  change spectralTerm (fun t => D.mass t) (fun t => f t + g t) = -D.datum.trace (fun t => f t + g t) at eq
  rw [h.spec.spectralTerm_add hf hc hg hd,
    D.datum.trace_add (isTraceTest_of_smooth hf hc) (isTraceTest_of_smooth hg hd),
    HS, ExplicitData.trace_conj] at eq
  have := congrArg Complex.re eq
  simp only [add_re, neg_re, conj_re] at *
  linarith

private lemma spectrum (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    spectralTerm (fun t => D.mass t) f = -D.datum.trace f := by
  refine ext (h.symm hf hc) ?_
  have := h.symm (f := fun t => I * f t) (by fun_prop) (hc.mul_left)
  simpa [spectralTerm_const_mul, ExplicitData.trace_const_mul] using congrArg Neg.neg this

private lemma spectral : IsSpectral D.datum.trace where
  hermitian f _ _ := by rw [ExplicitData.trace_conj, starRingEnd_self_apply]
  expansion := by
    refine ⟨∅, fun t => -(D.mass t : ℂ), ?_, fun f hf hc => ?_⟩
    · simpa using h.tempered
    · simpa [spectralTerm, polarTerm, tsum_neg] using
        congrArg Neg.neg (h.spectrum hf hc).symm

private lemma shifts_ok : ∀ μ ∈ D.datum.pos + D.datum.neg, -(1/2) < μ.re := by
  intro μ hμ
  exact lt_of_lt_of_le (by norm_num) (h.re μ (by simpa [datum] using hμ))

theorem unique [Uniqueness] (h' : D'.Good d) (analytic : D'.datum.IsAnalytic)
    (s : Set Nat.Primes) (hs : IsSparse s)
    (agree : ∀ᶠ p in cofinite, p ∉ s → D.b (p,1) = D'.b (p,1)) :
    D = D' := by
  have hsumm : Summable (s.indicator (fun p => primeWeight (p,1))) :=
    summable_subtype_iff_indicator.mp hs.summable_primeWeight_first
  obtain ⟨C,hC⟩ := h.bounded
  obtain ⟨C',hC'⟩ := h'.bounded
  obtain ⟨he,_⟩ := Uniqueness.compare h.spectral (D.datum.hasPrimeCoeffs h.shifts_ok)
    h.bounded analytic h'.shifts_ok h'.bounded (by
      refine (hsumm.mul_right (C+C')).of_norm_bounded_eventually (agree.mono ?_)
      intro p hp
      change ‖_ * (D.b _ - D'.b _)‖ ≤ _
      by_cases m : p ∈ s
      · have hn := (primeWeight_pos (p,1)).le
        rw [Set.indicator_of_mem m, norm_mul, norm_real, Real.norm_of_nonneg hn]
        exact mul_le_mul_of_nonneg_left
          ((norm_sub_le ..).trans (add_le_add (hC _) (hC' _))) hn
      · simp [m, hp m])
  have hmass := h.spec.ext h'.spec (fun f hf hc => by
    rw [h.spectrum hf hc, h'.spectrum hf hc, he f hf hc])
  have e := ExplicitData.ext_of_trace_eq he rfl
  apply TraceData.ext
  · exact congrArg ExplicitData.coeff e
  · exact Real.log_injOn_pos h.positive h'.positive (congrArg ExplicitData.logQ e)
  · exact congrArg ExplicitData.pos e
  · funext t; exact ofReal_injective (congrFun hmass t)

end Good
end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Recovery.TraceData
