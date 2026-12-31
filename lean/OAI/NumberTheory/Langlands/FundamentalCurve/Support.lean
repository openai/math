module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Metrizable.Uniformity

/-!
# Countable support for continuous maps on affine spectra

Used for packing and descent (FC:fm, rec). Also for oscillation separators.
-/

open Set Topology Filter PrimeSpectrum TopologicalSpace

namespace OAI.NumberTheory.Langlands.FundamentalCurve

/-- Uniform extension along a dense map when oscillation is arbitrarily small. -/
private theorem descendOsc {X Y M : Type*} [TopologicalSpace Y] [MetricSpace M]
    (p : X → Y) (hp : DenseRange p) (f : X → M) (hf : IsCompact (range f))
    (osc : ∀ ε > 0, ∀ y, ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧
      ∃ m : M, ∀ x, p x ∈ U → dist (f x) m ≤ ε) :
    ∃ g : C(Y, M), ∀ x, g (p x) = f x := by
  have ne (y : Y) : (comap p (𝓝 y)).NeBot := by
    apply comap_neBot
    intro s hs
    obtain ⟨_, ha, x, rfl⟩ := mem_closure_iff_nhds.1 (hp y) s hs
    exact ⟨x, ha⟩
  choose g _ hg using fun y =>
    hf.exists_clusterPt (f := map f (comap p (𝓝 y))) (le_principal_iff.mpr range_mem_map)
  have near {ε : ℝ} {U : Set Y} {m : M} (hu : IsOpen U)
      (h : ∀ x, p x ∈ U → dist (f x) m ≤ ε) {y} (hy : y ∈ U) :
      dist (g y) m ≤ ε := by
    suffices g y ∈ closure (Metric.closedBall m ε) from
      Metric.isClosed_closedBall.closure_subset this
    exact (hg y).mem_closure_of_mem _ ⟨U, hu.mem_nhds hy, fun x hx => h x hx⟩
  have cg : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro y
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ,hδ,d⟩ := exists_between hε
    obtain ⟨U,hu,hy,m,h⟩ := osc _ (half_pos hδ) y
    filter_upwards [hu.mem_nhds hy] with z hz
    exact (dist_triangle_right _ _ m).trans_lt ((add_le_add (near hu h hz)
      (near hu h hy)).trans_lt ((add_halves _).trans_lt d))
  refine ⟨⟨g,cg⟩, fun x => eq_of_forall_dist_le fun ε hε => ?_⟩
  obtain ⟨U,hu,hx,m,h⟩ := osc _ (half_pos hε) (p x)
  exact (dist_triangle_right _ _ m).trans ((add_le_add (near hu h hx) (h x hx)).trans_eq
    (add_halves _))

public section

universe u
variable {R : Type u} [CommRing R]

/-- A finite algebraic partition of unity subordinate to specified pointwise neighborhoods. -/
theorem exists_partition (U : PrimeSpectrum R → Set (PrimeSpectrum R))
    (h : ∀ x, U x ∈ 𝓝 x) :
    ∃ (ι : Type u) (_ : Fintype ι) (d : ι → R), ∑ i, d i = 1 ∧
      ∀ i, ∃ x, (basicOpen (d i) : Set (PrimeSpectrum R)) ⊆ U x := by
  choose V hv hx hs using fun x => isTopologicalBasis_basic_opens.mem_nhds_iff.mp (h x)
  choose r hr using hv
  have top : Ideal.span (range r) = ⊤ := by
    refine iSup_basicOpen_eq_top_iff.mp (top_unique ?_)
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, show x ∈ (basicOpen (r x) : Set _) from
      (hr x).ge (hx x)⟩
  obtain ⟨T,hT,h1⟩ := Submodule.mem_span_finite_of_mem_span
    (show (1:R) ∈ Ideal.span (range r) from top.symm ▸ Submodule.mem_top)
  obtain ⟨c,hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp
    (show 1 ∈ Ideal.span (range (Subtype.val : T → R)) by
      rw [Subtype.range_val]; exact h1)
  refine ⟨T, inferInstance, fun i => c i * i, hc, fun i => ?_⟩
  obtain ⟨x,e⟩ := hT i.property
  refine ⟨x, subset_trans ?_ (hs x)⟩
  rw [← hr x, e, basicOpen_mul]
  exact inter_subset_right

theorem denseRange_spec {A : Type*} [CommRing A] (i : A →+* R) (hi : Function.Injective i) :
    DenseRange (PrimeSpectrum.comap i) := by
  rw [denseRange_comap_iff_ker_le_nilRadical,
    (RingHom.injective_iff_ker_eq_bot i).mp hi]
  exact bot_le

variable {M : Type*} [TopologicalSpace M] [MetrizableSpace M]

/-- A continuous map into a metrizable space depends on countably many parameters.
Works for nonseparable/noncomplete targets too. -/
theorem countable_support (f : C(PrimeSpectrum R, M)) :
    ∃ s : Set R, s.Countable ∧ ∀ A : Type u, ∀ [CommRing A] (i : A →+* R),
      Function.Injective i → s ⊆ range i →
        ∃ g : C(PrimeSpectrum A, M), ∀ x, g (PrimeSpectrum.comap i x) = f x := by
  let := metrizableSpaceMetric M
  let ε (n : ℕ) : ℝ := 1 / (n+1)
  have pos n : 0 < ε n := one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)
  choose I fin d sumd sub using fun n => exists_partition
    (fun x => f ⁻¹' Metric.ball (f x) (ε n)) fun x =>
      f.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ (pos n))
  refine ⟨⋃ n, range (d n), countable_iUnion (fun n => countable_range _),
    fun A _ i hi hs => descendOsc _ (denseRange_spec i hi) f
      (isCompact_range f.continuous) ?_⟩
  intro e he y
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt he
  choose a ha using fun j => hs (mem_iUnion.mpr ⟨n, mem_range_self (f:=d n) j⟩)
  have sm : ∑ j, a j = 1 := by
    apply hi
    simp only [map_sum, ha, sumd, map_one]
  obtain ⟨j,hj⟩ : ∃ j, a j ∉ y.asIdeal := by
    by_contra! h
    apply (Ideal.IsPrime.ne_top inferInstance : y.asIdeal ≠ ⊤)
    rw [Ideal.eq_top_iff_one, ← sm]; exact y.asIdeal.sum_mem (fun j _ => h j)
  obtain ⟨x,hx⟩ := sub n j
  refine ⟨basicOpen (a j), (basicOpen _).isOpen, hj, f x, fun z hz => ?_⟩
  have hh := hx (show z ∈ basicOpen (d n j) by rw [← ha j]; exact hz)
  exact ((Metric.mem_ball.mp hh).trans hn).le

end
end OAI.NumberTheory.Langlands.FundamentalCurve
