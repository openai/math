module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison.FieldExhaustion
public import OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts.ChargeSupport
public import OAI.NumberTheory.Transcendence.Arith.Place.Infinity
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
## Reading the limiting laws

We spell out the orientation convention. Also record integrability,
and the full product bound for these laws.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison

open ExactCosts EmbeddingLaw Tensor Tensor.Flat OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open ProbabilityTheory Arith MeasureTheory Filter Topology
attribute [local instance] Arith.primes_fact

variable {t : ℝ} {v : RPlace}

namespace Probe

lemma integrable_eval (q : Probe v)
    {μ : Measure ((qbar →+* completedAt v) × Warm v t)} [IsFiniteMeasure μ] :
    Integrable (q.eval (t := t)) μ := by
  let X := q.J ⊕ (Σ i, q.X i)
  let x : X → qbar := Sum.elim q.coeff (fun i => q.tensor i.1 i.2)
  let g (y : X → completedAt v) (P : Warm v t) :=
    q.test (y ∘ Sum.inl) (fun i => P.log (q.layout i) (fun j => y (.inr ⟨i, j⟩)))
  have c y : Continuous (g y) :=
    (q.cont _).comp (continuous_pi fun i => Warm.continuous_log ..)
  exact integrable_draw x c measurable_fst measurable_snd

lemma cloud_iterated (q : Probe v) {B : ConicProfile qbar} (D : Sheet B Set.univ t) :
    q.cloud D = ∫ σ, ∫ P, q.eval (σ, P) ∂(D.law v trivial σ) ∂(sky qbar v) := by
  have := D.markov v trivial
  exact Measure.integral_compProd q.integrable_eval

variable {F : Fields} {n : ℕ} {b : ConicProfile (F.K n)} (D : Portion b t)

lemma integrable_arch (q : Probe none) (σ : F.K n →+* ℂ) :
    Integrable (fun P => q.test (σ ∘ F.rep n ∘ q.coeff)
      (fun i => Thermal.log P (q.layout i) (σ ∘ F.rep n ∘ q.tensor i))) (D.law σ) :=
  ((q.cont _).comp (continuous_pi fun _ => Thermal.continuous_log ..)
    ).integrable_of_hasCompactSupport (.of_compactSpace _)

lemma integrable_finite {p : Nat.Primes} (q : Probe (some p)) (σ : F.K n →+* ℂ_[p.val]) :
    letI := coldNorm p σ
    Integrable (fun P => q.test (σ ∘ F.rep n ∘ q.coeff)
      (fun i => OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.log P (q.layout i) (F.rep n ∘ q.tensor i))) (D.finiteAt p σ).law :=
  letI := coldNorm p σ
  ((q.cont _).comp (continuous_pi fun _ => OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.continuous_log ..)
    ).integrable_of_hasCompactSupport (.of_compactSpace _)

end Probe

variable {K : Type} [Field K]

namespace Orient

variable (i : RootI K)

def lit : Set (K →+* ℂ) := {σ | σ i.val = Complex.I}

lemma meas : MeasurableSet (lit i) := meas_path_eq ..

lemma flip (σ : K →+* ℂ) : mirror σ ∈ lit i ↔ σ ∉ lit i := by
  have h : (σ i.val)^2 = Complex.I^2 := by simp [← map_pow, i.sq]
  have n := (neg_eq_self (a := Complex.I)).not.mpr Complex.I_ne_zero
  change starRingEnd ℂ (σ i.val) = Complex.I ↔ σ i.val ≠ Complex.I
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with e|e <;> simp [e, n]

variable [CharZero K] [Algebra.IsAlgebraic ℚ K]

private local instance : IsProbabilityMeasure (sky K none) :=
  (show ∀ v, IsProbabilityMeasure (sky K v) from fun _ => inferInstance) none

def day : Measure (K →+* ℂ) := (2 : ENNReal) • (sky K none).restrict (lit i)

omit [CharZero K] [Algebra.IsAlgebraic ℚ K] in
lemma complement : mirror ⁻¹' lit i = (lit i)ᶜ := Set.ext (flip i)

instance probability : IsProbabilityMeasure (day i) := by
  constructor
  rw [day, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul, two_mul]
  have h := sky_mirror.measure_preimage (meas i).nullMeasurableSet
  rw [complement] at h
  nth_rw 2 [← h]
  rw [measure_add_measure_compl (meas i), measure_univ]

lemma integral_even {f : (K →+* ℂ) → ℝ}
    (hf : Integrable f (sky K none))
    (e : ∀ σ, f (mirror σ) = f σ) :
    ∫ σ, f σ ∂(day i) = ∫ σ, f σ ∂(sky K none) := by
  rw [day, integral_smul_measure, ENNReal.toReal_ofNat, smul_eq_mul, two_mul,
    ← integral_add_compl (meas i) hf]
  congr 1
  have h := sky_mirror.restrict_preimage (meas i)
  rw [complement] at h
  have a := hf.restrict (s := lit i)
  rw [← h.map_eq] at a ⊢
  rw [integral_map h.measurable.aemeasurable a.aestronglyMeasurable]
  simp_rw [e]

open Classical in
lemma morning (f : (K →+* ℂ) → ℝ) :
    ∫ σ, f σ ∂(day i) =
    ∫ σ, (if σ i.val = Complex.I then 2 else 0) * f σ ∂(sky K none) := by
  rw [day, integral_smul_measure, ENNReal.toReal_ofNat, smul_eq_mul,
    ← integral_indicator (meas i), ← integral_const_mul]
  congr 1
  funext σ
  by_cases h : σ i.val = Complex.I
  · rw [Set.indicator_of_mem (show σ ∈ lit i from h), ite_eq_left h]
  · rw [Set.indicator_of_notMem (show σ ∉ lit i from h), ite_eq_right h, zero_mul, mul_zero]

lemma integral_ok {B : ConicProfile K} {s} (D : Sheet B s t) (hv : v ∈ s)
    {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (x : X → K) :
    Integrable (fun σ => ∫ P, Warm.log P L (σ ∘ x) ∂(D.law v hv σ)) (sky K v) := by
  have h := integrable_log (μ := D.joint v hv) L x measurable_fst measurable_snd
  unfold Sheet.joint Measure.compProd at h
  exact h.integral_compProd

/-- At infinity one may take the daylit mean instead. -/
lemma mean {B : ConicProfile K} {s} (D : Sheet B s t)
    {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (x : X → K) :
    D.mean none D.arch L x =
      ∫ σ, ∫ P, Warm.log P L (σ ∘ x) ∂(D.law none D.arch σ) ∂(day i) := by
  rw [D.mean_iterated]
  refine (integral_even i ?_ (fun σ => ?_)).symm
  · exact integral_ok D D.arch L x
  rw [← D.mirror, integral_map Thermal.continuous_conjugate.measurable.aemeasurable
    (Warm.continuous_log (v := none) (t := t) L _).aestronglyMeasurable]
  congr 1
  funext P
  exact congrArg (Thermal.log P L)
    (show starRingEnd ℂ ∘ mirror σ ∘ x = σ ∘ x from funext fun _ => star_star _)

end Orient

open Orient

open Classical in
lemma day_singleton [NumberField K] (i : RootI K) (σ : K →+* ℂ) :
    day i {σ} = if σ i.val = Complex.I
        then 2 * (Module.finrank ℚ K : ENNReal)⁻¹ else 0 := by
  rw [day, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' (meas i)]
  split
  · rename_i h
    rw [Set.singleton_inter_of_mem (show σ ∈ lit i from h), sky_singleton]
  · rename_i h
    rw [Set.singleton_inter_of_notMem (show σ ∉ lit i from h), measure_empty, mul_zero]

open Classical in
/-- We may test at the oriented embeddings: add an orientation cutoff.
Orienting element = square root of −1 in qbar. -/
def Probe.orient (i : RootI qbar) (q : Probe none) : Probe none :=
  { q with
    J := Option q.J
    coeffList := inferInstance
    coeff := Option.elim' i.val q.coeff
    test y z := (if y none = Complex.I then 2 else 0) * q.test (y ∘ some) z
    cont _ := continuous_const.mul (q.cont _) }

lemma Probe.safe {B : ConicProfile qbar} (D : Sheet B Set.univ t)
    {μ : Measure (qbar →+* completedAt v)} [IsFiniteMeasure μ] (q : Probe v) :
    ∫ σ, ∫ P, q.eval (σ, P) ∂(D.law v trivial σ) ∂μ =
      ∫ d, q.eval d ∂(μ ⊗ₘ D.law v trivial) := by
  have := D.markov v trivial
  exact (Measure.integral_compProd q.integrable_eval).symm

lemma Probe.oriented_law {B : ConicProfile qbar} (D : Sheet B Set.univ t)
    (i : RootI qbar) (q : Probe none) :
    (q.orient i).cloud D = ∫ d, q.eval d ∂(day i ⊗ₘ D.law none trivial) := by
  rw [cloud_iterated, ← q.safe D, morning]
  congr 1
  funext σ
  rw [← integral_const_mul]
  rfl

lemma Probe.oriented_stage {F : Fields} {n : ℕ} {b : ConicProfile (F.K n)} (D : Portion b t)
    (i : RootI qbar) (q : Probe none) (j : RootI (F.K n))
    (h : F.rep n i.val = j.val) :
    (q.orient i).stage F D = ∫ σ, ∫ P, q.test (σ ∘ F.rep n ∘ q.coeff)
      (fun a => Thermal.log P (q.layout a) (σ ∘ F.rep n ∘ q.tensor a))
        ∂(D.law σ) ∂(day j) := by
  rw [stage, morning, integral_sky, ← h]
  congr 1
  funext σ
  exact integral_const_mul _ _

-- Cf. CurvePeriods.RootI QI; also its Good orientation
lemma standard : ∃ i : RootI qbar, (i.val : ℂ) = Complex.I :=
  ⟨⟨⟨Complex.I, Complex.isIntegral_I ℚ⟩, Subtype.ext Complex.I_sq⟩, rfl⟩

lemma stage_i (i : RootI qbar) (F : Fields) (n : ℕ) (h : i.val ∈ F.K n) :
    ∃ j : RootI (F.K n), F.rep n i.val = j.val :=
  ⟨⟨⟨i.val, h⟩, Subtype.ext i.sq⟩, dite_eq_left h⟩

variable [CharZero K] [Algebra.IsAlgebraic ℚ K]
variable {B : ConicProfile K} {X : Type} [Fintype X] [Nonempty X]

private lemma read_mean {s} (D : Sheet B s t) (hv : v ∈ s)
    {μ : Measure (K →+* completedAt v)} [IsFiniteMeasure μ]
    (L : Layout Plane X) (x : X → K) :
    ∫ σ, ∫ P, Warm.log P L (σ ∘ x) ∂(D.law v hv σ) ∂μ =
      ∫ d, d.2.log L (d.1 ∘ x) ∂(μ ⊗ₘ D.law v hv) :=
  (Measure.integral_compProd (integrable_log L x measurable_fst measurable_snd)).symm

lemma day_mean (i : RootI K) {s} (D : Sheet B s t) (L : Layout Plane X) (x : X → K) :
    D.mean none D.arch L x =
      ∫ d, d.2.log L (d.1 ∘ x) ∂(day i ⊗ₘ D.law none D.arch) :=
  (mean i D L x).trans (read_mean D D.arch L x)

/-- The full product bound also holds for a bridge sheet over Qbar. -/
lemma product_bound (D : Sheet B Set.univ t) (h : D.Bridge) (L : Layout Plane X) (x : X → K)
    (hx : x ≠ 0) :
    Summable (fun v => D.mean v trivial L x - B.log L x) ∧
      0 ≤ ∑' v, (D.mean v trivial L x - B.log L x) := by
  let f (v) := D.mean v trivial L x - B.log L x
  let g (v) := t * tailFee v x
  have pay : ∀ᶠ s : Finset RPlace in atTop, 0 ≤ ∑ v ∈ s, f v := by
    filter_upwards [eventually_ge_atTop (insert none (tailFee_finite x).toFinset)] with s hs
    have e (v) : (if v ∈ s then 0 else tailFee v x) = 0 := by
      split
      · rfl
      · rename_i hv
        by_contra n
        exact hv (hs (Finset.mem_insert_of_mem ((tailFee_finite x).mem_toFinset.mpr n)))
    have u := h.partial_sum L hx s (fun _ _ => trivial) (hs (Finset.mem_insert_self ..))
    simp only [e, tsum_zero, mul_zero, add_zero] at u
    rwa [← Finset.sum_attach]
  have sg : Summable g := (summable_tailFee x).mul_left _
  have p v : 0 ≤ g v - f v :=
    sub_nonneg.mpr (sub_le_iff_le_add'.mpr (D.mean_upper v trivial L x))
  have s : Summable (fun v => g v - f v) := by
    refine summable_of_sum_le (c := (∑' v, g v) + 1) p fun u => ?_
    obtain ⟨w, uw, a, b⟩ := ((eventually_ge_atTop u).and (pay.and
      (sg.hasSum.eventually (gt_mem_nhds (lt_add_one _))))).exists
    refine (Finset.sum_le_sum_of_subset_of_nonneg uw (fun _ _ _ => p _)).trans ?_
    rw [Finset.sum_sub_distrib]
    exact (sub_le_self _ a).trans (le_of_lt b)
  have sf : Summable f := by simpa using sg.sub s
  exact ⟨sf, ge_of_tendsto sf.hasSum pay⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison
