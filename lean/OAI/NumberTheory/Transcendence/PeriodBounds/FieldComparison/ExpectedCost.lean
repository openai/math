module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison.Inequality
import OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts.EmbeddingLaws

/-!
## Expected prices in a number field

Some lemmas for `Portion` and `SpreadDescent`. Compare
`Schanuel.Places.Feasibility` (`Ticket.price_pi`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts

open FieldComparison EmbeddingLaw Tensor Tensor.Flat OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open ProbabilityTheory Arith MeasureTheory Filter Topology TopologicalSpace
attribute [local instance] Arith.primes_fact
open scoped BigOperators

variable {K : Type} [Field K] {t : ℝ} {B : ConicProfile K}
variable {X I : Type} [Fintype I] {A : I → Type}

scoped instance (priority := low) secondCountableRime
    [Countable K] [OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue K] :
    SecondCountableTopology (OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice K t) := by
  let : NormedField K := OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue.ν.toNormedField
  have : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue.IsNorm K := ⟨fun _ => rfl⟩
  exact thermalₚSecond _ _

private lemma comp_tpi {F : Type} [Field F] (σ : K →+* F) (x : ∀ i, A i → K) :
    σ ∘ tpi x = tpi (fun i => σ ∘ x i) := by funext; exact map_prod ..

private lemma comp_ne {F : Type} [Field F] (σ : K →+* F) {x : X → K} (hx : x ≠ 0) :
    σ ∘ x ≠ 0 :=
  fun e => hx (funext fun _ => σ.injective ((congrFun e _).trans (map_zero σ).symm))

lemma ConicProfile.log_tpi [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (B : ConicProfile K) (L : ∀ i, Layout Plane (A i)) {x} (hx : ∀ i, x i ≠ 0) :
    B.log (Layout.pi L) (tpi x) = ∑ i, B.log (L i) (x i) := by
  unfold ConicProfile.log ice
  rw [comp_tpi,B.z.prod,Real.log_prod]
  exact fun i _ => (B.pos _ (hx i)).ne'

lemma ConicProfile.log_translate [Finite X] [Nonempty X] (B : ConicProfile K) (L : Layout Plane X)
    (x) (z : Plane) :
    B.log (L.map (z + ·)) x = B.log L x := by
  apply (div_left_inj' (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne').mp
  simpa only [id_eq,add_comm _ z,Layout.map_id,ConicProfile.log,ice,Profile.log,Real.logb] using
    OAI.NumberTheory.Transcendence.PeriodRelations.Score.Conic.log_translate B.conic L (B.incl ∘ x) id z

lemma size_tpi [DecidableEq I] [∀ i, Fintype (A i)]
    (v : RPlace) (x : ∀ i, A i → completedAt v) :
    size v (tpi x) = ∏ i, size v (x i) := by
  cases v
  · exact eu_tpi x
  · exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.vectorSupNorm_tpi x

lemma tailFee_tpi [CharZero K] [Algebra.IsAlgebraic ℚ K]
    [DecidableEq I] [∀ i, Fintype (A i)] (v : RPlace) {x : ∀ i, A i → K}
    (hx : ∀ i, x i ≠ 0) :
    tailFee v (tpi x) = ∑ i, tailFee v (x i) := by
  unfold tailFee
  rw [← integral_finsetSum]
  · congr; ext σ
    rw [comp_tpi,size_tpi,Real.log_prod]
    exact fun i _ => (size_pos _ (comp_ne _ (hx i))).ne'
  · exact fun _ _ => integrable_event _ (fun y => Real.log (size v y)) measurable_id

namespace SpreadDescent

variable [OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue K] (D : SpreadDescent K B t)

lemma integrable_log [Finite X] [Nonempty X] (L : Layout Plane X) (x) :
    Integrable (fun P => P.log L x) D.law :=
  (OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.continuous_log ..).integrable_of_hasCompactSupport (.of_compactSpace _)

lemma ae_support [Countable K] : ∀ᵐ P ∂D.law, P ∈ D.law.support :=
  Measure.support_mem_ae

-- As Sky PriceBounds.log_upper.
lemma log_upper [Fintype X] [Nonempty X] {P} (h : P ∈ D.law.support)
    (L : Layout Plane X) (x) :
    P.log L x ≤ B.log L x + t * Real.log (OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.vectorSupNorm x) := by
  change Real.log (P.ρ ..) ≤ Real.log (B.ρ ..) + _
  by_cases hx : x = 0
  · simp [hx,P.zero,B.zero,OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.vectorSupNorm_zero]
  have w := Real.log_le_log (P.pos L hx) (D.upper P h L x)
  rwa [Real.log_mul (B.pos _ hx).ne' (Real.rpow_pos_of_pos (OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.vectorSupNorm_pos hx) _).ne',
    Real.log_rpow (OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.vectorSupNorm_pos hx)] at w

lemma integral_upper [Countable K] [Fintype X] [Nonempty X]
    (L : Layout Plane X) (x) :
    ∫ P, P.log L x ∂D.law ≤ B.log L x + t * Real.log (OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.vectorSupNorm x) := by
  simpa using integral_mono_ae (D.integrable_log L x) (integrable_const _)
    (D.ae_support.mono fun _ h => D.log_upper h L x)

end SpreadDescent

variable [NumberField K]

lemma eu_coldNorm [Fintype X] (p : Nat.Primes) (σ : K →+* ℂ_[p.val]) (x : X → K) :
    letI := coldNorm p σ
    OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.vectorSupNorm x = size (some p) (σ ∘ x) := by
  let := coldNorm p σ
  exact le_antisymm
    (OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.vectorSupNorm_le (OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.vectorSupNorm_nonneg (σ ∘ x)) fun i => OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.norm_le_vectorSupNorm _ i)
    (OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.vectorSupNorm_le (OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.vectorSupNorm_nonneg x) fun i => OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.norm_le_vectorSupNorm x i)

namespace Portion

variable (D : Portion B t)

lemma integrable_log [Finite X] [Nonempty X]
    (σ : K →+* ℂ) (L : Layout Plane X) (y) :
    Integrable (fun P => P.log L y) (D.law σ) :=
  (Thermal.continuous_log ..).integrable_of_hasCompactSupport (.of_compactSpace _)

lemma ae_support (σ : K →+* ℂ) :
    ∀ᵐ P ∂D.law σ, P ∈ (D.law σ).support :=
  Measure.support_mem_ae

lemma mean_none [Finite X] [Nonempty X] (L : Layout Plane X) (x) :
    D.mean none L x = (archSheet D).mean none (by rfl) L x := by
  rw [Sheet.mean_iterated, integral_sky]
  rfl

lemma mean_upper [Fintype X] [Nonempty X] (v : RPlace) (L : Layout Plane X) (x) :
    D.mean v L x ≤ B.log L x + t * tailFee v x := by
  obtain _|p := v
  · rw [mean_none]
    exact (archSheet D).mean_upper ..
  rw [mean,tailFee,integral_sky,Finset.mul_expect,
    ← Finset.expect_const (Finset.univ_nonempty (α := K →+* ℂ_[p.val])) (B.log L x),
    ← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun σ _ => ?_
  let := coldNorm p σ
  have : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  simpa only [eu_coldNorm] using (D.finiteAt p σ).integral_upper L x

lemma mean_tpi [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (v : RPlace) (L : ∀ i, Layout Plane (A i)) {x} (hx : ∀ i, x i ≠ 0) :
    D.mean v (Layout.pi L) (tpi x) = ∑ i, D.mean v (L i) (x i) := by
  obtain _|p := v <;> simp only [mean] <;> rw [← Finset.expect_sum_comm] <;>
    refine Finset.expect_congr rfl fun σ _ => ?_
  · simp_rw [comp_tpi,Thermal.log_prod _ _ (fun i => comp_ne σ (hx i))]
    exact integral_finsetSum _ fun _ _ => D.integrable_log ..
  · let := coldNorm p σ
    simp_rw [OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.log_prod _ _ hx]
    exact integral_finsetSum _ fun _ _ => SpreadDescent.integrable_log ..

lemma mean_translate [Finite X] [Nonempty X]
    (v : RPlace) (L : Layout Plane X) (x) (z : Plane) :
    D.mean v (L.map (z + ·)) x = D.mean v L x := by
  obtain _|p := v <;> rw [mean,mean] <;> refine Finset.expect_congr rfl fun σ _ => ?_
  · have h : MeasurePreserving (fun P => P.translate z) (D.law σ) (D.law σ) :=
      ⟨(Thermal.continuous_translate z).measurable, (D.kind σ).invariant z⟩
    have e := integral_map (μ := D.law σ) h.measurable.aemeasurable
      (Thermal.continuous_log t L (σ ∘ x)).aestronglyMeasurable
    simpa only [h.map_eq,Thermal.translate_log] using e.symm
  · let := coldNorm p σ
    have e := integral_map (μ := (D.finiteAt p σ).law)
      (OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.continuous_translate z).measurable.aemeasurable
      (OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.continuous_log t L x).aestronglyMeasurable
    simpa only [SpreadDescent.invariant,OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.translate_log] using e.symm

end Portion

end OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts
