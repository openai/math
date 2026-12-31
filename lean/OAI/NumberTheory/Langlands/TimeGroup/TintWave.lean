module

import OAI.LieTheory.Langlands.Ops
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveForm
public import OAI.NumberTheory.Langlands.TimeGroup.TintMean
public import OAI.NumberTheory.Langlands.LambdaLemmas
import OAI.LieTheory.Langlands.Bump
import OAI.NumberTheory.Langlands.Distribution
import OAI.NumberTheory.Langlands.TimeGroup.Test
import OAI.NumberTheory.Langlands.LieInstance
import OAI.NumberTheory.Langlands.Riesz
import OAI.NumberTheory.Langlands.FinPlace.PrimeLemmas

/-!
# Determining intensity via tinting
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.TimeGroup

open LieTheory.Langlands

open ArithmeticIntersections _root_.MeasureTheory Set Filter
open scoped ENNReal BigOperators

variable {G : Type} [Group G] [TopologicalSpace G]
  [IsCompactLie G] [MeasurableSpace G] [BorelSpace G]
  {W : LieWave G} {f : TimeGroup G → ℝ}

private def tilted (f : TimeGroup G → ℝ) : TimeGroup G → ℝ :=
  fun z => Real.exp (z.1.toAdd / 2) * f z

omit [MeasurableSpace G] [BorelSpace G] in
private theorem tilt (hf : IsGroupTest f) : IsGroupTest (tilted f) :=
  hf.mul_left (smooth_time.postcomp (φ := fun x => Real.exp (x/2)) (by fun_prop))

omit [IsCompactLie G] [MeasurableSpace G] [BorelSpace G] [TopologicalSpace G] in
private theorem even :
    (fun z : TimeGroup G => tint f z.2 z.1.toAdd) =
    (2:ℝ)⁻¹ • (tilted f + fun z => tilted f z⁻¹) := by
  ext z
  rw [tint,div_eq_inv_mul]
  rfl

omit [MeasurableSpace G] [BorelSpace G] in
theorem tint_test (hf : IsGroupTest f) :
    IsGroupTest (fun z : TimeGroup G => tint f z.2 z.1.toAdd) := by
  rw [even]
  exact ((tilt hf).add (tilt hf).comp_inv).const_smul _

theorem tint_fee (h : IsWaveForm W) (hf : IsGroupTest f)
    (n : 1 ∉ tsupport f) :
    (W.L fun z => tintC f z.2 z.1.toAdd).re =
      ∫ z, f z ∂lambda W.Ω := by
  change W.Lreal (fun z => tint f z.2 z.1.toAdd) = _
  have t := tilt hf
  rw [even,h.Lreal_smul _ (t.add t.comp_inv), h.Lreal_add t t.comp_inv,
      h.Lreal_inv t, ← two_mul, inv_mul_cancel_left₀ (by norm_num : (2:ℝ) ≠ 0),
      integral_lambda]
  exact h.off_real t (fun a => n (tsupport_mul_subset_right a))

private theorem determine {μ : Measure (TimeGroup G)} (h : IsWaveForm W)
    (m : μ {1} = 0)
    (pay : ∀ f : TimeGroup G → ℝ, 0 ≤ f → IsGroupTest f → 1 ∉ tsupport f →
      Credits (W.L fun z => tintC f z.2 z.1.toAdd).re
        (∫⁻ z, ENNReal.ofReal (f z) ∂μ)) :
    lambda W.Ω = μ := by
  have t : TestsOffOne fun f : TimeGroup G → ℝ => 0 ≤ f ∧ IsGroupTest f ∧ 1 ∉ tsupport f := by
    refine ⟨fun x => x.2.1.continuous, fun x => x.2.1.hasCompactSupport, fun x => x.2.2,?_⟩
    intro K U hk hu n s
    obtain ⟨f,hf,k,s,b,one⟩ := exists_smooth_tsupport hk (hu.mem_nhdsSet.mpr s)
    exact ⟨f,⟨fun z => (b z).1, ⟨hf,k⟩, fun x => n (s x)⟩,
      b,fun z hz => subset_of_mem_nhdsSet one hz,s⟩
  have fin : FiniteOffOne μ := by
    refine ⟨m,?_⟩
    intro K k n
    obtain ⟨f,⟨nn,hf,o⟩,_,one,_⟩ := t.bump k (isClosed_singleton (x := 1)).isOpen_compl
      (by simp) (by rintro _ hz rfl; exact n hz)
    have g : μ K ≤ ∫⁻ z, ENNReal.ofReal (f z) ∂μ := by
      rw [← lintegral_indicator_one k.measurableSet]
      exact lintegral_mono (Set.indicator_le (fun z hz => by simp [one z hz]))
    rw [← (pay f nn hf o).2] at g
    exact g.trans_lt ENNReal.ofReal_lt_top
  apply h.finiteOffOne.lambda.ext_of_integral fin t
  rintro f ⟨nn,hf,o⟩
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall nn) hf.continuous.aestronglyMeasurable
      (μ := μ), ← (pay f nn hf o).2, ENNReal.toReal_ofReal (pay f nn hf o).1,
      tint_fee h hf o]

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  [IsCompactLie Gal(K/ℚ)]

theorem intensity_via_tint {V : LieWave Gal(K/ℚ)} (h : IsWaveForm V)
    {c} (hc : c ∈ conjugations K)
    (cert : ∀ f : TimeGroup Gal(K/ℚ) → ℝ, IsGroupTest f → f 1 = 0 →
      TintRegular f ∧
      {q : FinPlace K × ℤ | primeRow f q.1 q.2 ≠ 0}.Finite ∧
      (V.L fun z => tintC f z.2 z.1.toAdd).re =
        (𝔼 g, archPay f (g*c*g⁻¹)) +
        ∑' v : FinPlace K, (Place.finite v).weight * ∑' j, primeRow f v j) :
    lambda V.Ω = artinLambda K := by
  apply determine h
  · rw [artinLambda, Measure.add_apply, (finiteOffOne_archMean K).zero,
      zero_add, Measure.sum_apply _ (measurableSet_singleton _)]
    simp [primeMean, measureAvg_apply, FinPlace.primeLambda_one]
  intro f n t o
  have z := image_eq_zero_of_notMem_tsupport o
  obtain ⟨reg,fin,eq⟩ := cert f t z
  rw [eq,artinLambda,lintegral_add_measure]
  exact (arch_credits f n hc t.continuous.measurable reg z).add (prime_credits f n fin)

end OAI.NumberTheory.Langlands.TimeGroup
