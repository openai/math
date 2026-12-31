module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Basic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Spectral
public import OAI.NumberTheory.Langlands.Explicit.SpectralDefs
import OAI.NumberTheory.Langlands.TimeMultLemmas
import OAI.NumberTheory.Langlands.URep.CylChar
import OAI.NumberTheory.Langlands.FrequencyBound.FrequencyBasic
import OAI.NumberTheory.Langlands.UOpsOps

/-!
# Spectral and polar terms as sums
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wave

open TimeGroup _root_.MeasureTheory
open scoped ComplexConjugate ContDiff

variable {K : Type*} [Group K] [TopologicalSpace K]

public lemma exists_polarTerm (X : URep.Class (TimeGroup K)) :
    ∃ p, ∀ h, poleTerm X h = Explicit.polarTerm p h := by
  let s := X.finite_timeMult_support.toFinset
  let p (a : ℂ) := s.1.map (fun t : ℝ ↦ (a + Complex.I * t, (X.timeMult t : ℂ)))
  refine ⟨p (1/2) + p (-1/2), fun h ↦ ?_⟩
  rw [poleTerm, tsum_eq_sum (s := s)]
  · simp_rw [mul_add]
    rw [Finset.sum_add_distrib]
    simp only [p, Explicit.polarTerm, Multiset.map_add, Multiset.sum_add, Multiset.map_map]
    rfl
  · intro t ht
    have : X.timeMult t = 0 := by simpa [s] using ht
    simp [this]

variable [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K]
  {μ : Measure (TimeGroup K)} {D : (TimeGroup K → ℂ) → ℂ}

public lemma Basic.hermitian (b : Basic D μ) (X : URep.Class (TimeGroup K))
    {h : ℝ → ℂ} (hd : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :
    D (fun z ↦ h z.1.toAdd * X.char z) =
      conj (D (fun z ↦ conj (h (-z.1.toAdd)) * X.char z)) := by
  have ht : CylTest (fun z ↦ h z.1.toAdd * X.char z) :=
    (cylTest_of_time hd hc).mul_right X.urep.cylSmooth_char
  rw [← b.inversion ht, ← starRingEnd_self_apply (D _), ← b.real ht.comp_inv]
  simp only [map_mul, URep.Class.char_inv, starRingEnd_self_apply]
  rfl

public theorem TimeSpectral.isSpectral
    {Z : URep.Class (TimeGroup K) → Measure ℝ}
    (s : TimeSpectral D Z) (b : Basic D μ)
    (X : URep.Class (TimeGroup K)) :
    Explicit.IsSpectral (fun h ↦ D (fun z ↦ h z.1.toAdd * X.char z)) where
  hermitian _ := b.hermitian X
  expansion := by
    obtain ⟨p,hp⟩ := exists_polarTerm X
    have hb := s.bound X
    refine ⟨p, fun t ↦ -((Z X).real {t} : ℂ), ⟨2, ?_⟩, fun h hd hc ↦ ?_⟩
    · simpa [abs_of_nonneg measureReal_nonneg] using hb.summable_weight
    · rw [s.formula X hd hc, hp, hb.integral_eq_tsum (hb.integrable_angFT hd hc)]
      simp only [neg_mul, tsum_neg, sub_eq_add_neg, Complex.real_smul]

end OAI.NumberTheory.Langlands.FundamentalCurve.Wave
