module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Signal
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Moment law and support point
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source

open Filter
open scoped Topology ComplexConjugate
open MeasureTheory
open scoped NNReal

abbrev disk : Set ℂ := Metric.closedBall 0 1

private lemma integ (μ : Measure disk) [IsFiniteMeasure μ] (f : C(disk, ℂ)) :
    Integrable f μ :=
  f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

private def avg (μ : Measure disk) [IsFiniteMeasure μ] : C(disk, ℂ) →L[ℂ] ℂ :=
  let I : C(disk, ℂ) →ₗ[ℂ] ℂ := {
    toFun := fun f ↦ ∫ z, f z ∂μ
    map_add' := fun f g ↦ integral_add (integ _ f) (integ _ g)
    map_smul' := fun c f ↦ integral_smul (μ := μ) c f
  }
  I.mkContinuous (μ.real Set.univ) fun f ↦ by
    rw [mul_comm]
    exact norm_integral_le_of_norm_le_const (.of_forall fun z ↦ f.norm_coe_le_norm z)

private abbrev X : C(disk, ℂ) := (ContinuousMap.id ℂ).restrict disk

private def mon (m n : ℕ) := X ^ m * star X ^ n

private lemma by_monomials (L : C(disk, ℂ) →L[ℂ] ℂ) (h : ∀ m n, L (mon m n) = 0)
    (f : C(disk, ℂ)) : L f = 0 := by
  let good (a : C(disk, ℂ)) := ∀ m n, L (mon m n * a) = 0
  let p (g : C(disk, ℂ)) := ∀ a, good a → good (a * g)
  suffices p f by simpa [mon] using this 1 (by simpa [good]) 0 0
  refine ContinuousMap.induction_on_of_compact (p := p) ?_ ?_ ?_ ?_ ?_ ?_ _
  · intro c a ha m n
    have : a * .const _ c = c • a := by ext; simp [mul_comm]
    rw [this, mul_smul_comm, map_smul, ha, smul_zero]
  · intro a ha m n
    convert ha (m + 1) n using 2
    change mon m n * (a * X) = _
    unfold mon
    ring
  · intro a ha m n
    convert ha m (n + 1) using 2
    change mon m n * (a * star X) = _
    unfold mon
    ring
  · intro g k hg hk a ha m n
    rw [mul_add, mul_add, map_add, hg a ha, hk a ha, add_zero]
  · intro g k hg hk a ha
    rw [← mul_assoc]
    exact hk _ (hg _ ha)
  · intro g hg a ha m n
    have c : IsClosed {g | L (mon m n * (a * g)) = 0} :=
      isClosed_eq (by fun_prop) continuous_const
    exact c.mem_of_frequently_of_tendsto (hg.mono fun k hk ↦ hk a ha m n) tendsto_id

@[expose] public def Mean (U : Set Nat.Primes) (f : Nat.Primes → ℂ) (c : ℂ) :=
  ∀ a b : ℝ, a < b → Tendsto (fun t ↦ ∑ p ∈ primesIn U a b t, weightP p * f p)
    atTop (𝓝 ((b - a : ℝ) * c))

variable {U : Set Nat.Primes}

private lemma cluster (z : Nat.Primes → disk)
    (h : Mean U (fun _ ↦ 1) 1) (a b : ℝ) (hab : a < b) (l : Ultrafilter ℤ)
    (hl : (l : Filter ℤ) ≤ atTop) :
    ∃ μ : FiniteMeasure disk, μ.mass = (b - a).toNNReal ∧ ∀ f : C(disk, ℂ),
      Tendsto (fun t ↦ ∑ p ∈ primesIn U a b t, weightP p * f (z p))
        (l : Filter ℤ) (𝓝 (avg μ f)) := by
  have nn (p) : 0 ≤ weightP p :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast p.prop.one_lt.le)) (by positivity)
  let M (t) : FiniteMeasure disk :=
    ⟨∑ p ∈ primesIn U a b t, (weightP p).toNNReal • Measure.dirac (z p), inferInstance⟩
  have eq (f : C(disk, ℂ)) (t) :
      ∫ x, f x ∂(M t) = ∑ p ∈ primesIn U a b t, weightP p * f (z p) := by
    dsimp [M]
    rw [integral_finsetSum_measure (fun p _ ↦ integ _ f)]
    simp [NNReal.smul_def, Real.coe_toNNReal _ (nn _)]
  have lim : Tendsto (fun t ↦ (M t).mass) l (𝓝 (b - a).toNNReal) := by
    have hc : Tendsto (fun t ↦ ∫ _ : disk, (1 : ℂ) ∂(M t)) l (𝓝 ↑(b - a : ℝ)) := by
      change Tendsto (fun t ↦ ∫ x, (1 : C(disk, ℂ)) x ∂(M t)) _ _
      simp_rw [eq]
      simpa using (h a b hab).mono_left hl
    simpa [Function.comp_def, Measure.real, ← FiniteMeasure.ennreal_mass] using
      (continuous_real_toNNReal.tendsto _).comp ((Complex.continuous_re.tendsto _).comp hc)
  let C := (b - a).toNNReal + 1
  obtain ⟨μ, _, hμ⟩ := (isCompact_setOfPred_finiteMeasure_le_of_compactSpace disk C)
    |>.ultrafilter_le_nhds (l.map M) (le_principal_iff.mpr
      (show ∀ᶠ t in (l : Filter ℤ), (M t).mass ≤ C from
        lim.eventually (ge_mem_nhds (lt_add_one _))))
  change Tendsto M (l : Filter ℤ) (𝓝 μ) at hμ
  refine ⟨μ, tendsto_nhds_unique hμ.mass lim, fun f ↦ ?_⟩
  simp_rw [← eq]
  exact (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hμ
    (.mkOfCompact f)

private lemma limit (z : Nat.Primes → disk)
    (h : Mean U (fun _ ↦ 1) 1) (hm : ∀ m n, ∃ c, Mean U (fun p ↦ mon m n (z p)) c) :
    ∃ μ : Measure disk, IsProbabilityMeasure μ ∧ ∀ f : C(disk, ℂ),
      Mean U (fun p ↦ f (z p)) (∫ x, f x ∂μ) := by
  obtain ⟨μ, h1, hμ⟩ := cluster z h 0 1 zero_lt_one _ (Ultrafilter.of_le _)
  refine ⟨μ, ⟨by rw [← FiniteMeasure.ennreal_mass, h1]; simp⟩, fun f a b hab ↦ ?_⟩
  rw [tendsto_iff_ultrafilter]
  intro l hl
  obtain ⟨ν, _, hν⟩ := cluster z h a b hab l hl
  suffices (avg ν - ((b - a : ℝ) : ℂ) • avg μ) f = 0 by
    rw [← show avg ν f = ((b - a : ℝ) : ℂ) * ∫ x, f x ∂μ from sub_eq_zero.mp this]
    exact hν f
  apply by_monomials
  intro m n
  obtain ⟨c, hc⟩ := hm m n
  have e := tendsto_nhds_unique (hμ (mon m n))
    ((hc 0 1 zero_lt_one).mono_left (Ultrafilter.of_le _))
  simp [tendsto_nhds_unique (hν (mon m n)) ((hc a b hab).mono_left hl), e]

@[expose] public def peak (z : ℂ) : ℝ := ‖(z + 1) / 2‖ ^ 2

private lemma peak_lt (z : disk) (hz : z.val ≠ 1) : peak z < 1 := by
  have e : 4 * peak z + ‖z.val - 1‖ ^ 2 = 2 * (‖z.val‖ ^ 2 + 1) := by
    unfold peak
    rw [norm_div, Complex.norm_ofNat, div_pow]
    simp [Complex.sq_norm, Complex.normSq_apply]
    ring
  have : ‖z.val‖ ≤ 1 := by simpa using Metric.mem_closedBall.mp z.prop
  nlinarith [norm_nonneg z.val, sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz))]

private lemma in_support (μ : Measure disk) [IsProbabilityMeasure μ] (D : ℕ)
    (h : ∀ n : ℕ, 1 ≤ (n + 1 : ℝ) ^ D * ‖∫ x, (peak x.val : ℂ) ^ n ∂μ‖) :
    1 ∈ (μ.map Subtype.val).support := by
  by_contra hx
  let K : Set disk := Subtype.val ⁻¹' (μ.map Subtype.val).support
  have kc : IsClosed K := Measure.isClosed_support.preimage continuous_subtype_val
  have ka : ∀ᵐ z ∂μ, z ∈ K :=
    ae_of_ae_map continuous_subtype_val.aemeasurable Measure.support_mem_ae
  obtain ⟨z, hz, hm⟩ := kc.isCompact.exists_isMaxOn ka.exists
    (f := fun z ↦ peak z.val) (by unfold peak; fun_prop)
  have small := peak_lt z (fun e ↦ hx (e ▸ (show z.val ∈ _ from hz)))
  have nn (x) : 0 ≤ peak x := sq_nonneg _
  have lim := tendsto_pow_const_mul_const_pow_of_lt_one D (nn z) small
  have lim' := lim.const_mul ((2 : ℝ) ^ D)
  rw [mul_zero] at lim'
  obtain ⟨n, hn, ne⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    (lim'.eventually (gt_mem_nhds zero_lt_one))).exists
  apply not_lt_of_ge (h n)
  calc
    _ ≤ (2 * n : ℝ) ^ D * peak z ^ n := by
      have : 1 ≤ (n : ℝ) := by exact_mod_cast hn
      gcongr
      · linarith
      rw [← mul_one (peak z ^ n), ← probReal_univ (μ := μ)]
      apply norm_integral_le_of_norm_le_const
      filter_upwards [ka] with x hK
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (nn _)]
      exact pow_le_pow_left₀ (nn _) (hm hK) _
    _ < 1 := by rw [mul_pow, mul_assoc]; exact ne

public theorem circle (z : Nat.Primes → ℂ) (hz : ∀ p, ‖z p‖ ≤ 1)
    (h : Mean U (fun _ ↦ 1) 1)
    (hm : ∀ m n : ℕ, ∃ c, Mean U (fun p ↦ (z p) ^ m * conj (z p) ^ n) c)
    (hp : ∃ D : ℕ, ∀ n : ℕ, ∃ c, Mean U (fun p ↦ (peak (z p) : ℂ) ^ n) c ∧
      1 ≤ (n + 1 : ℝ) ^ D * ‖c‖) :
    ∃ μ : Measure ℂ, IsProbabilityMeasure μ ∧ 1 ∈ μ.support ∧
      ∀ a b : ℝ, a < b → ∀ f : ℂ → ℝ, Continuous f →
        Tendsto (fun t ↦ ∑ p ∈ primesIn U a b t, weightP p * f (z p))
          atTop (𝓝 ((b - a) * ∫ x, f x ∂μ)) := by
  let z' : Nat.Primes → disk :=
    fun p ↦ ⟨z p, Metric.mem_closedBall.mpr (by simpa using hz p)⟩
  obtain ⟨μ, hμ, hlim⟩ := limit z' h hm
  refine ⟨μ.map Subtype.val, (Measure.isProbabilityMeasure_map_iff
    continuous_subtype_val.aemeasurable).mpr inferInstance, ?_, fun a b hab f hf ↦ ?_⟩
  · obtain ⟨D, hD⟩ := hp
    apply in_support μ D
    intro n
    obtain ⟨c, hc, le⟩ := hD n
    have e := tendsto_nhds_unique (hlim
      ⟨fun x ↦ (peak x : ℂ) ^ n, by unfold peak; fun_prop⟩ 0 1 zero_lt_one)
      (hc 0 1 zero_lt_one)
    simp at e
    rwa [e]
  · rw [integral_map continuous_subtype_val.aemeasurable hf.aestronglyMeasurable]
    have hc : Tendsto (fun t ↦ ∑ p ∈ primesIn U a b t, (weightP p : ℂ) * f (z p))
        atTop (𝓝 ((b - a : ℝ) * ∫ x, (f x.val : ℂ) ∂μ)) :=
      hlim ⟨fun x ↦ (f x : ℂ), by fun_prop⟩ a b hab
    simpa [Function.comp_def, integral_complex_ofReal] using
      (Complex.continuous_re.tendsto _).comp hc

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source
