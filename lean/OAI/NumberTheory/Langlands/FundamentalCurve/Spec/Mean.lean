module

public import OAI.NumberTheory.Langlands.Profile.Basic
public import Mathlib.MeasureTheory.Function.L2Space
import OAI.NumberTheory.Langlands.Profile.MeanOps
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Condition
import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Energy

/-!
# Attaining a real block: analytic estimates for slot specialization
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spec

open Filter _root_.MeasureTheory Set
open scoped Topology InnerProductSpace

variable {ι : Type*} {l : Filter ι} [NeBot l]

section Selection

variable {H E : Type*}
  [NormedAddCommGroup H]
  [NormedAddCommGroup E] [CompleteSpace E]

/-- Sampling lemma for recognition. Labels belong to a fixed compact set,
but the sampling spaces and laws can vary. -/
lemma select {Y : Type*} [TopologicalSpace Y] {Z d : Type*}
    (F : Y → Z → d → H) {K : Set Y} (hk : IsCompact K)
    (hf : ∀ z j, ContinuousOn (fun y => F y z j) K)
    (A : Z → E → H) (hc : ∀ z, Continuous (A z)) (ha : ∃ z, Isometry (A z))
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    (p : ∀ i, Ω i → Y) (v : ∀ i, d → Ω i → E)
    (hp : ∀ i, ∀ᵐ x ∂μ i, p i x ∈ K)
    (hi : ∀ i z j, Integrable (fun x => ‖A z (v i j x) - F (p i x) z j‖ ^ 2) (μ i))
    (ht : ∀ z j, Tendsto (fun i => ∫ x, ‖A z (v i j x) - F (p i x) z j‖ ^ 2 ∂μ i) l (𝓝 0)) :
    ∃ y ∈ K, ∀ j, ∃ x, ∀ z, A z x = F y z j := by
  classical
  obtain ⟨u, _, hu, tu⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let L (i) (t : Z × d) (x) := ‖A t.1 (v i t.2 x) - F (p i x) t.1 t.2‖ ^ 2
  have key (s : Finset (Z × d) × ℕ) :
      ∃ y, ∃ w : d → E, y ∈ K ∧ ∀ t ∈ s.1, ‖A t.1 (w t.2) - F y t.1 t.2‖ ^ 2 < u s.2 := by
    have tsum : Tendsto (fun i => ∑ t ∈ s.1, ∫ x, L i t x ∂μ i) l (𝓝 0) := by
      simpa using tendsto_finsetSum s.1 (fun t _ => ht t.1 t.2)
    obtain ⟨i, h⟩ := (tsum.eventually (gt_mem_nhds (hu s.2))).exists
    have : ∃ x, p i x ∈ K ∧ (∑ t ∈ s.1, L i t x) < u s.2 := by
      by_contra! hn
      apply not_le.mpr h
      calc
        _ = ∫ _x, u s.2 ∂μ i := by simp
        _ ≤ ∫ x, ∑ t ∈ s.1, L i t x ∂μ i :=
          integral_mono_ae (integrable_const _) (integrable_finsetSum _ fun _ _ => hi i _ _)
            ((hp i).mono hn)
        _ = _ := integral_finsetSum _ fun _ _ => hi i _ _
    obtain ⟨x, hx, hx'⟩ := this
    refine ⟨_, fun j => v i j x, hx, fun t ht => lt_of_le_of_lt ?_ hx'⟩
    exact Finset.single_le_sum (f := fun t => L i t x) (fun _ _ => sq_nonneg _) ht
  choose y w hy hw using key
  let U := Ultrafilter.of (atTop (α := Finset (Z × d) × ℕ))
  obtain ⟨a, hak, ty⟩ := isCompact_iff_ultrafilter_le_nhds'.mp hk
    (U.map y) (Ultrafilter.mem_map.mpr (show ∀ᶠ s in U, y s ∈ K from .of_forall hy))
  refine ⟨a, hak, fun j => ?_⟩
  have t (z) : Tendsto (fun s => A z (w s j)) U (𝓝 (F a z j)) := by
    have e := (hf z j _ hak).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨show Tendsto y U (𝓝 a) from ty, .of_forall hy⟩)
    have d : Tendsto (fun s => ‖A z (w s j) - F (y s) z j‖ ^ 2) U (𝓝 0) := by
      refine Tendsto.mono_left ?_ (Ultrafilter.of_le _)
      have ts : Tendsto (Prod.snd (α := Finset (Z × d)) (β := ℕ)) atTop atTop :=
        tendsto_atTop.2 fun n => (eventually_ge_atTop (∅, n)).mono fun _ h => h.2
      refine squeeze_zero' (.of_forall fun _ => sq_nonneg _) ?_ (tu.comp ts)
      filter_upwards [eventually_ge_atTop ({(z, j)}, 0)] with s hs
      exact (hw s (z, j) (hs.1 (Finset.mem_singleton_self _))).le
    have d' : Tendsto (fun s => A z (w s j) - F (y s) z j) U (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa using d.sqrt
    simpa [Function.comp_def] using d'.add e
  obtain ⟨z, iz⟩ := ha
  obtain ⟨x, hx⟩ := iz.isClosedEmbedding.isClosed_range.mem_of_tendsto
    (t z) (.of_forall fun _ => ⟨_, rfl⟩)
  have tw : Tendsto (fun s => w s j) U (𝓝 x) :=
    iz.isEmbedding.tendsto_nhds_iff.mpr (hx.symm ▸ t z)
  exact ⟨x, fun z => tendsto_nhds_unique (((hc z).tendsto _).comp tw) (t z)⟩

end Selection

open TimeGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]

def mean (ρ : TimeGroup G → M) (p : Profile G) :=
  p.mass⁻¹ • ∫ z, p z • ρ z ∂kappa G

variable [FiniteDimensional ℝ M]

lemma apply_mean {ρ : TimeGroup G → M} (hc : Continuous ρ) (p : Profile G)
    (L : M →ₗ[ℝ] ℝ) : L (mean ρ p) = mean (fun z => L (ρ z)) p := by
  have := FiniteDimensional.complete ℝ M
  unfold mean
  change L.toContinuousLinearMap _ = _
  rw [map_smul, ← ContinuousLinearMap.integral_comp_comm _ (p.integrable_smul_continuous hc)]
  simp

variable {V H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

section Estimate

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure μ] in
lemma mean_integral_inner {ρ : TimeGroup G → M} (hc : Continuous ρ) (p : Profile G)
    {C : Ω → M →L[ℝ] V} (hi : ∀ a, MemLp (fun x => C x a) 2 μ) {B : Ω → V} (ib : MemLp B 2 μ) :
    mean (fun z => ∫ x, ⟪C x (ρ z), B x⟫_ℝ ∂μ) p =
      ∫ x, ⟪C x (mean ρ p), B x⟫_ℝ ∂μ := by
  let L : M →ₗ[ℝ] ℝ := {
    toFun := fun a => ∫ x, ⟪C x a, B x⟫_ℝ ∂μ
    map_add' := fun a b => by
      simp_rw [map_add, inner_add_left]
      exact integral_add (integrable_inner (hi _) ib) (integrable_inner (hi _) ib)
    map_smul' := fun c a => by simp [real_inner_smul_left, integral_const_mul] }
  exact (apply_mean hc p L).symm

omit [FiniteDimensional ℝ M] in
/-- Correlation with a chosen target dominates correlation of the mean.
The sign is enough, though here the premise also implies equality. -/
lemma corr {J T : Type*} [Countable J] [Nonempty J] [MeasurableSpace T]
    (e : V →ₗᵢ[ℝ] H) (m a : M)
    {v : Ω → H} {C : Ω → M →L[ℝ] V} {B : J → Ω' → V}
    (iv : MemLp v 2 μ) (iC : ∀ x, MemLp (fun ω => C ω x) 2 μ)
    (iB : ∀ j, MemLp (B j) 2 ν) (hB : ∀ᵐ ω ∂ν, DenseRange fun j => B j ω)
    {t : Ω × Ω' → T} (ht : Measurable t)
    (hv : ∀ j, Visible (μ.prod ν) t fun ω => ‖C ω.1 a + B j ω.2‖)
    (hm : ∀ j s, MeasurableSet s →
      (∫ ω in t ⁻¹' s, ⟪v ω.1, e (B j ω.2)⟫_ℝ ∂(μ.prod ν)) =
      ∫ ω in t ⁻¹' s, ⟪C ω.1 m, B j ω.2⟫_ℝ ∂(μ.prod ν)) :
    (∫ ω, ⟪C ω m, C ω a⟫_ℝ ∂μ) ≤
      ∫ ω, ⟪v ω, e (C ω a)⟫_ℝ ∂μ := by
  let c ω x := e (C ω x)
  let b j ω := e (B j ω)
  have ic (x) : MemLp (fun ω => c ω x) 2 μ := e.toContinuousLinearMap.comp_memLp' (iC x)
  have ib (j) : MemLp (b j) 2 ν := e.toContinuousLinearMap.comp_memLp' (iB j)
  let g ω := v ω - c ω m
  have ig : MemLp g 2 μ := iv.sub (ic _)
  suffices h : 0 ≤ ∫ ω, ⟪g ω, c ω a⟫_ℝ ∂μ by
    simp_rw [g, inner_sub_left] at h
    rw [integral_sub (integrable_inner iv (ic _)) (integrable_inner (ic _) (ic _))] at h
    simpa [c] using h
  rw [← (measurePreserving_fst (μ := μ) (ν := ν)).map_eq, integral_map measurable_fst.aemeasurable
    (by rw [measurePreserving_fst.map_eq]; exact (integrable_inner ig (ic _)).1)]
  refine mixed_nonneg ((ic a).comp_measurePreserving measurePreserving_fst)
    (fun j => (ib j).comp_measurePreserving measurePreserving_snd)
    (ig.comp_measurePreserving measurePreserving_fst) ?_ ht ?_ ?_
  · filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae hB] with ω h ε hε
    simp only [Function.comp_apply, c, b, ← map_add, LinearIsometry.norm_map]
    exact h.exists_mem_open (s := {x | ‖C ω.1 a + x‖ < ε})
      (isOpen_lt (by fun_prop) continuous_const) ⟨-C ω.1 a, by simpa⟩
  · simpa only [Function.comp_apply, c, b, ← map_add, LinearIsometry.norm_map]
  · intro j s hs
    simp only [Function.comp_apply, g, inner_sub_left]
    rw [integral_sub]
    case hf => exact
      (integrable_inner (iv.comp_measurePreserving measurePreserving_fst)
        ((ib j).comp_measurePreserving measurePreserving_snd)).integrableOn
    case hg => exact
      (integrable_inner ((ic _).comp_measurePreserving measurePreserving_fst)
        ((ib j).comp_measurePreserving measurePreserving_snd)).integrableOn
    simp only [b, c, e.inner_map_map]
    rw [hm j s hs]
    exact sub_nonpos.mpr le_rfl

end Estimate

omit [NeBot l] [FiniteDimensional ℝ M] in
lemma mse_tendsto (e : V →ₗᵢ[ℝ] H)
    {m : ι → M} {w : ι → ℝ} {z z₁ : M} {t₀ : ℝ}
    (ht : Tendsto m l (𝓝 z)) (hw : Tendsto w l (𝓝 t₀))
    {K : Set (M →L[ℝ] V)} (hk : IsCompact K)
    (hn : ∀ A ∈ K, ‖A z‖ ^ 2 = t₀ * ‖A z₁‖ ^ 2)
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    (v : ∀ i, Ω i → H) (C : ∀ i, Ω i → M →L[ℝ] V)
    (iv : ∀ i, MemLp (v i) 2 (μ i))
    (iC : ∀ i x, MemLp (fun ω => C i ω x) 2 (μ i))
    (hC : ∀ i, ∀ᵐ ω ∂μ i, C i ω ∈ K)
    (hb : ∀ i, (∫ ω, ‖v i ω‖ ^ 2 ∂μ i) ≤
      w i * ∫ ω, ‖C i ω z₁‖ ^ 2 ∂μ i)
    (hm : ∀ i, (∫ ω, ⟪C i ω (m i), C i ω z⟫_ℝ ∂μ i)
      ≤ ∫ ω, ⟪v i ω, e (C i ω z)⟫_ℝ ∂μ i) :
    Tendsto (fun i => ∫ ω, ‖v i ω - e (C i ω z)‖ ^ 2 ∂μ i) l (𝓝 0) := by
  let x i := (m i, w i)
  let y := (z, t₀)
  have t : Tendsto x l (𝓝 y) := ht.prodMk_nhds hw
  let f (x : M × ℝ) (A : M →L[ℝ] V) :=
    (x.2 * ‖A z₁‖ ^ 2 - 2 * ⟪A x.1, A z⟫_ℝ) + ‖A z‖ ^ 2
  have fc : Continuous (Function.uncurry f) := by unfold Function.uncurry f; fun_prop
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨u, v', hu, _, hy, hv, h⟩ := generalized_tube_lemma
    (isCompact_singleton (x := y)) hk (isOpen_lt fc (continuous_const (y := ε / 2))) (by
      rintro ⟨x, A⟩ ⟨hx, ha⟩
      obtain rfl : x = y := hx
      change f y A < _
      simp only [f, y, real_inner_self_eq_norm_sq, hn A ha]
      linarith)
  filter_upwards [t.eventually (hu.mem_nhds (hy rfl))] with i hi
  have il := integrable_sq (iC i z)
  have i1 := (integrable_sq (iC i z₁)).const_mul (x i).2
  have i2 := (integrable_inner (iC i (x i).1) (iC i z)).const_mul 2
  have b : (∫ ω, f (x i) (C i ω) ∂μ i) ≤ ε / 2 :=
    calc
      _ ≤ ∫ _ω, ε / 2 ∂μ i := integral_mono_ae ((i1.sub' i2).add il) (integrable_const _) (by
        filter_upwards [hC i] with ω hω
        exact le_of_lt (@h (x i, C i ω) ⟨hi, hv hω⟩))
      _ = _ := by simp
  unfold f at b
  rw [integral_add (i1.sub' i2) il, integral_sub i1 i2,
    integral_const_mul, integral_const_mul] at b
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  simp_rw [norm_sub_sq_real, e.norm_map]
  have i3 := integrable_sq (iv i)
  have i4 : Integrable (fun ω => 2 * ⟪v i ω, e (C i ω z)⟫_ℝ) (μ i) :=
    (integrable_inner (iv i) (e.toContinuousLinearMap.comp_memLp' (iC i _))).const_mul 2
  rw [integral_add (i3.sub' i4) il, integral_sub i3 i4, integral_const_mul]
  dsimp [x] at b
  linarith [hb i, hm i]

end OAI.NumberTheory.Langlands.FundamentalCurve.Spec
