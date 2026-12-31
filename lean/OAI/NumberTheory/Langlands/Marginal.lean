module

public import OAI.NumberTheory.Langlands.ArtinContact
public import OAI.NumberTheory.Langlands.MarginalCalc
import OAI.NumberTheory.Langlands.FinPlace.PrimeLemmas
import OAI.NumberTheory.Langlands.LFieldConjugations
import OAI.NumberTheory.Langlands.PointRestrict
import OAI.NumberTheory.Langlands.PlacesRational
import OAI.NumberTheory.Langlands.PrimeBasic

/-! # Marginals via Artin contacts -/

public section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory TimeGroup GField Set

namespace FinPlace

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  (v : FinPlace K)

theorem sum_pitchWeight (j : ℤ) (hj : 0 < j) :
    ∑ g, v.pitchWeight j g = logPrime v.p := by
  classical
  rw [← Fintype.sum_subtype_add_sum_subtype (fun g => v.IsFrobPow g j)]
  have he : ∀ g : {g // v.IsFrobPow g j},
      v.pitchWeight j g = logPrime v.p / v.ramIdx ℚ := by
    intro g
    rw [v.pitchWeight_of_ne g.prop hj.ne', min_eq_left, mul_one]
    exact Real.one_le_exp (mul_nonneg (by exact_mod_cast hj.le) (logPrime_pos _).le)
  have hc : Nat.card {g // v.IsFrobPow g j} = v.ramIdx ℚ := v.card_fiber _
  have hn : (v.ramIdx ℚ : ℝ) ≠ 0 := by exact_mod_cast (v.ramIdx_pos ℚ).ne'
  have hz : ∀ g : {g // ¬ v.IsFrobPow g j}, v.pitchWeight j g = 0 :=
    fun g => v.pitchWeight_eq_zero g.prop
  simp_rw [he,hz,Finset.sum_const,Finset.card_univ,← Nat.card_eq_fintype_card,hc,
    smul_zero,add_zero,nsmul_eq_mul,mul_div_cancel₀ _ hn]

theorem primeLambda_positive :
    (v.primeLambda.map (fun z => z.1.toAdd)).restrict (Ioi 0) =
      positiveMarginal (logPrime v.p) :=
  v.primeLambda_positive_aux v.pitchWeight_nonneg v.sum_pitchWeight

end FinPlace

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K] [ArtinContact K]

theorem ArtinContact.marginal : ContactMarginal K where
  positive x := by
    rw [x.positive_marginalOn (GalCompact.artin K qi), ← x.restrict_rational qi.base]
    cases h : x.place qi.base with
    | finite v =>
      rw [prime x qi v h, v.primeLambda_positive, Place.restrict_finite, Place.finite_period,
        FinPlace.q_rat, FinPlace.p_restrict]
      rfl
    | infinite v =>
      obtain ⟨c,-,e⟩ := arch x qi v h
      rw [e, archLambda_positive]
      rfl

theorem ArtinContact.plus : ContactPlus K where
  plus x hz := by
    rw [← x.restrict_rational qi.base] at hz
    cases h : x.place qi.base with
    | finite v =>
      rw [h, Place.restrict_finite] at hz
      exact ((Place.finite_period_pos _).ne' hz).elim
    | infinite v =>
      obtain ⟨c,hc,e⟩ := arch x qi v h
      refine x.plus_part _ (fun he => ?_) e
      exact one_notMem_conjugations le_rfl ⟨_,he ▸ hc⟩

end OAI.NumberTheory.Langlands
