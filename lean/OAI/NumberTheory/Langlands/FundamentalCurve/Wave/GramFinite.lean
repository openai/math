module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.GramLaws
import OAI.NumberTheory.Langlands.Beta
import OAI.NumberTheory.Langlands.PrimeMeasure
import OAI.NumberTheory.Langlands.PrimeBasic
import OAI.NumberTheory.Langlands.URep.URepBasic
import OAI.NumberTheory.Langlands.Cyl
import OAI.NumberTheory.Langlands.TimeGroup.Test

/-!
# Finiteness of irreducibles with bounded cost and controlled primes

A variant of fc:orb:countable consistent with sparse omission conventions:
only ask for character values constant on prime-power slices, and allow
a fixed sparse set of exceptions.

Compare the spectral lower bound from `GramLaws` to the prime side.
As in the manuscript's Gram argument. We include *all* exponents in the
finite prime-coordinate vectors on one large window, and use total finite
mass for the residual tail.
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wave

open Function Filter Set _root_.MeasureTheory TimeGroup
open scoped ComplexConjugate

variable {K : Type*} [Group K] [TopologicalSpace K] [MeasurableSpace K] [Wave K]

/-- Character deterministic on the p-power slices. -/
@[expose] public def FixedAt (ρ : UDual K) (p : Nat.Primes) : Prop :=
  ∀ k : ℕ+, ∃ c : ℂ, ‖c‖ ≤ ρ.dim ∧
    ∀ᵐ z ∂omega K, z.1.toAdd = primeTime (p, k) → ρ.char z.2 = c

private lemma near_pair {ι X : Type*} [Finite ι] [Infinite X]
    (c : X → ι → ℂ) {D ε : ℝ} (hε : 0 < ε) (hc : ∀ x i, ‖c x i‖ ≤ D) :
    ∃ x y : X, x ≠ y ∧ ∀ i, ‖c x i - c y i‖ ≤ ε := by
  let u := Infinite.natEmbedding X
  obtain ⟨v, _, r, hr, ht⟩ :=
    (isCompact_univ_pi fun _ : ι => isCompact_closedBall (0 : ℂ) D).tendsto_subseq
      (x := c ∘ u) fun n i _ => by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hc _ _
  have : ∀ᶠ n in atTop, ∀ i, ‖c (u (r n)) i - c (u (r (n+1))) i‖ ≤ ε := by
    refine eventually_all.mpr fun i => ?_
    have h := tendsto_pi_nhds.mp ht i
    exact (h.sub (h.comp (tendsto_add_atTop_nat 1))).norm.eventually
      (ge_mem_nhds (by simpa))
  obtain ⟨n, hn⟩ := this.exists
  exact ⟨_, _, u.injective.ne (hr (Nat.lt_succ_self n)).ne, hn⟩

private def tail (S : Set Nat.Primes) : Set ℝ :=
  Ici 1 \ (primeTime '' {m | m.1 ∉ S})

private lemma tail_meas (S) : MeasurableSet (tail S) :=
  measurableSet_Ici.diff ((to_countable _).image _).measurableSet

private lemma close_chars (S : Set Nat.Primes) (X : Set (UDual K)) (hX : X.Infinite)
    {D : ℕ} (hd : ∀ ρ ∈ X, ρ.dim = D)
    (hf : ∀ ρ ∈ X, ∀ p ∉ S, FixedAt ρ p)
    (H : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ ∈ X, ∃ σ ∈ X, ρ ≠ σ ∧
      ∀ᵐ z ∂omega K, z.1.toAdd ∈ Icc 1 H \ tail S →
        ‖ρ.char z.2 - σ.char z.2‖ ≤ ε := by
  let I := {m : Nat.Primes × ℕ+ | m.1 ∉ S ∧ primeTime m ≤ H}
  have hI : I.Finite :=
    (mem_cofinite.mp (tendsto_primeTime (eventually_gt_atTop H))).subset
      fun _ h => not_lt_of_ge h.2
  have := hI.to_subtype
  have := hX.to_subtype
  obtain ⟨c, hc⟩ := Classical.skolem.mp fun r : X =>
    Classical.skolem.mp fun i : I => hf _ r.2 _ i.2.1 i.1.2
  obtain ⟨r, s, hn, hrs⟩ := near_pair (D := D) c hε fun r i => by
    rw [← hd _ r.2]; exact (hc r i).1
  refine ⟨_, r.2, _, s.2, Subtype.val_injective.ne hn, ?_⟩
  filter_upwards [ae_all_iff.mpr fun i => (hc r i).2, ae_all_iff.mpr fun i => (hc s i).2]
    with z hr hs hz
  have ht : z.1.toAdd ∈ primeTime '' {m | m.1 ∉ S} := by
    by_contra h; exact hz.2 ⟨hz.1.1, h⟩
  obtain ⟨m, hm, e⟩ := ht
  let i : I := ⟨m, hm, e.trans_le hz.1.2⟩
  rw [hr i e.symm, hs i e.symm]
  exact hrs i

open scoped ENNReal

private lemma tail_mass [BorelSpace K] (h : GramLaws K) {S : Set Nat.Primes}
    (hs : IsSparse S) :
    omega K ((fun z => z.1.toAdd) ⁻¹' tail S) < ∞ := by
  have hp : Measurable (fun z : TimeGroup K => z.1.toAdd) :=
    Continuous.measurable (by exact continuous_fst)
  have he := congrArg (fun μ : Measure ℝ => μ (tail S)) h.marginal
  rw [Measure.restrict_apply (tail_meas _), inter_eq_left.mpr
      (show tail S ⊆ Ioi 0 from fun _ h => mem_Ioi.mpr (zero_lt_one.trans_le h.1)),
      Measure.map_apply hp (tail_meas _)] at he
  have hz : primeMeasure Sᶜ (tail S) = 0 := by
    have : ∀ᵐ x ∂primeMeasure Sᶜ, x ∉ tail S :=
      primeMeasure_ae_iff.mpr fun i hi => hi.2 ⟨_, i.2, rfl⟩
    simpa using (ae_iff.mp this)
  rw [he, ← betaMeasure_add_prime_compl S, Measure.add_apply, hz, add_zero]
  exact lt_of_le_of_lt (measure_mono sdiff_subset) (hs.betaMeasure_Ici_lt_top zero_lt_one)

private lemma split_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hms : μ s < ∞) (hmt : μ t < ∞) {A B : ℝ} (hB : 0 ≤ B)
    {f : X → ℂ} (hf : ∀ x, ‖f x‖ ≤ A) (hz : ∀ x ∉ s, f x = 0)
    (hb : ∀ᵐ x ∂μ, x ∈ s \ t → ‖f x‖ ≤ B) :
    (∫ x, f x ∂μ).re ≤ μ.real t * A + μ.real s * B := by
  have hi : Integrable (t.indicator fun _ => A) μ :=
    (integrable_indicator_iff ht).mpr (integrableOn_const hmt.ne)
  have hj : Integrable (s.indicator fun _ => B) μ :=
    (integrable_indicator_iff hs).mpr (integrableOn_const hms.ne)
  refine (Complex.re_le_norm _).trans ((norm_integral_le_of_norm_le (hi.add hj) ?_).trans_eq ?_)
  · filter_upwards [hb] with x hx
    rw [Pi.add_apply]
    by_cases ht : x ∈ t
    · rw [indicator_of_mem ht]
      exact (hf x).trans (le_add_of_nonneg_right (indicator_nonneg (fun _ _ => hB) x))
    rw [indicator_of_notMem ht, zero_add]
    by_cases hs : x ∈ s
    · rw [indicator_of_mem hs]
      exact hx ⟨hs, ht⟩
    · rw [indicator_of_notMem hs, hz x hs, norm_zero]
  · rw [integral_add' hi hj, integral_indicator hs, integral_indicator ht,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]

variable [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [BorelSpace K]

private lemma gram_upper (h : GramLaws K) (b : Probe) {S : Set Nat.Primes} (hs : IsSparse S)
    {R H M : ℝ} (hM : ∀ x, ‖b.φ x‖ ≤ M) (hH : support (b.shift R) ⊆ Icc 1 H)
    {ρ σ : UDual K} {D : ℕ} (hd : ρ.dim = D) (hd' : σ.dim = D)
    {ε : ℝ} (hε : 0 ≤ ε) (he : ∀ᵐ z ∂omega K, z.1.toAdd ∈ Icc 1 H \ tail S →
      ‖ρ.char z.2 - σ.char z.2‖ ≤ ε) :
    b.gram ρ ρ R - b.gram ρ σ R ≤
      (omega K).real ((fun z => z.1.toAdd) ⁻¹' tail S) * (M * (D * (D + (D : ℝ)))) +
      (omega K).real ((fun z => z.1.toAdd) ⁻¹' Icc 1 H) * (M * (D * ε)) := by
  let π (z : TimeGroup K) := z.1.toAdd
  have hp : Measurable π := Continuous.measurable (by exact continuous_fst)
  let s := π ⁻¹' Icc 1 H
  have hc : IsCompact s := isProperMap_time.isCompact_preimage isCompact_Icc
  have hn : 1 ∉ s := fun h => (not_le_of_gt zero_lt_one) (show (1:ℝ) ≤ 0 from h.1)
  let f (τ : UDual K) := b.gramTest ρ τ R
  have hf (τ) : CylTest (f τ) := b.cylTest_gram _ _ _
  have hsu (τ) : support (f τ) ⊆ s :=
    fun z hz => hH (show b.shift R (π z) ≠ 0 from left_ne_zero_of_mul hz)
  have ho (τ) : 1 ∉ tsupport (f τ) := fun hh =>
    hn (closure_minimal (hsu τ) hc.isClosed hh)
  have hi (τ) := h.finite.integrable (hf τ).continuous (hf τ).hasCompactSupport (ho τ)
  have hm := (norm_nonneg _).trans (hM 0)
  have hr (x) : ‖ρ.char x‖ ≤ D := by rw [← hd]; exact ρ.urep.norm_char_le _
  have hs' (x) : ‖σ.char x‖ ≤ D := by rw [← hd']; exact σ.urep.norm_char_le _
  have hdif (z : TimeGroup K) {a : ℝ} (ha : ‖ρ.char z.2 - σ.char z.2‖ ≤ a) :
      ‖f ρ z - f σ z‖ ≤ M * (D * a) := by
    unfold f Probe.gramTest
    rw [← mul_sub, ← mul_sub, ← map_sub, norm_mul, norm_mul, Complex.norm_conj]
    exact mul_le_mul (hM _) (mul_le_mul (hr _) ha (norm_nonneg _) (by positivity))
      (by positivity) hm
  change (L K (f ρ)).re - (L K (f σ)).re ≤ _
  rw [h.off (hf ρ) (ho ρ), h.off (hf σ) (ho σ),
    ← Complex.sub_re, ← integral_sub (hi ρ) (hi σ)]
  refine split_integral hc.measurableSet (hp (tail_meas S)) (h.finite.lt_top hc hn)
    (tail_mass h hs) (by positivity) (fun z => hdif z ?_) ?_ ?_
  · exact (norm_sub_le ..).trans (add_le_add (hr _) (hs' _))
  · intro z hz
    have e (τ) : f τ z = 0 := Classical.byContradiction fun hh => hz (hsu τ hh)
    rw [e, e, sub_zero]
  · filter_upwards [he] with z hz hz' using hdif z (hz hz')

private lemma finite_exact (h : GramLaws K) (b : Probe)
    {S : Set Nat.Primes} (hs : IsSparse S) (D : ℕ) (C : ℝ) :
    {ρ : UDual K | ρ.dim = D ∧ b.cost ρ ≤ C ∧ ∀ p ∉ S, FixedAt ρ p}.Finite := by
  by_contra hn
  obtain ⟨M, hM⟩ := b.compact.exists_bound_of_continuous b.smooth.continuous
  obtain ⟨a, ha⟩ := b.compact.bddBelow
  let π (z : TimeGroup K) := z.1.toAdd
  let L := b.pole 0 - 2 * (D : ℝ)^2 * (b.scalar K - 4*C)
  let U := (omega K).real (π ⁻¹' tail S) * (M * (D * (D + (D : ℝ))))
  obtain ⟨R, hR, hp⟩ := ((eventually_ge_atTop (1 - a)).and
    (b.pole_atTop.eventually (eventually_gt_atTop (L + (U + 1))))).exists
  obtain ⟨H, hhi⟩ := (b.shift_compact R).bddAbove
  have hH : support (b.shift R) ⊆ Icc 1 H := by
    intro x hx
    have : a ≤ x - R := ha (subset_tsupport _ hx)
    exact ⟨by linarith, hhi (subset_tsupport _ hx)⟩
  obtain ⟨ε, hε, he⟩ : ∃ ε : ℝ, 0 < ε ∧
      (omega K).real (π ⁻¹' Icc 1 H) * (M * (D * ε)) < 1 := by
    let g (ε : ℝ) := (omega K).real (π ⁻¹' Icc 1 H) * (M * (D * ε))
    have hc : Continuous g := by unfold g; fun_prop
    have ht := (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
    have hpos : ∀ᶠ x in nhdsWithin (0 : ℝ) (Ioi 0), 0 < x := self_mem_nhdsWithin
    exact (hpos.and (ht.eventually (gt_mem_nhds
      (show g 0 < 1 by simp [g])))).exists
  obtain ⟨ρ, hρ, σ, hσ, hne, hc⟩ :=
    close_chars S _ hn (D := D) (fun _ h => h.1) (fun _ h => h.2.2) H hε
  have hu := gram_upper h b hs hM hH hρ.1 hσ.1 hε.le hc
  have hl := h.gap b hρ.2.1 hσ.2.1 (hσ.1.trans hρ.1.symm) hne R
  rw [hρ.1] at hl
  have hlt : U + 1 < b.gram ρ ρ R - b.gram ρ σ R :=
    lt_of_lt_of_le (by unfold L at hp; linarith only [hp]) hl
  exact lt_irrefl _ (hlt.trans (hu.trans_lt (by gcongr)))

/-- Only finitely many irreducible characters with bounded dimension and cost
and with deterministic prime-power slices outside a fixed sparse set. -/
public theorem GramLaws.finite_cost (h : GramLaws K) (b : Probe)
    {S : Set Nat.Primes} (hs : IsSparse S) (D : ℕ) (C : ℝ) :
    {ρ : UDual K | ρ.dim ≤ D ∧ b.cost ρ ≤ C ∧ ∀ p ∉ S, FixedAt ρ p}.Finite :=
  ((finite_Iic D).biUnion (fun d _ => finite_exact h b hs d C)).subset fun ρ hr =>
    mem_iUnion₂.mpr ⟨ρ.dim, hr.1, rfl, hr.2⟩

public theorem GramLaws.countable (h : GramLaws K)
    (hf : ∀ ρ : UDual K, ∀ᶠ p in cofinite, FixedAt ρ p) : Countable (UDual K) := by
  classical
  obtain ⟨b⟩ : Nonempty Probe := inferInstance
  rw [← countable_univ_iff]
  refine (countable_iUnion (fun S : Finset Nat.Primes => countable_iUnion
    fun d => countable_iUnion fun c : ℕ => (finite_exact h b
      (isSparse_of_finite S.finite_toSet) d c).countable)).mono fun ρ _ => ?_
  have hS := mem_cofinite.mp (hf ρ)
  obtain ⟨c, hc⟩ := exists_nat_ge (b.cost ρ)
  exact mem_iUnion.mpr ⟨hS.toFinset, mem_iUnion₂.mpr ⟨ρ.dim, c, rfl, hc, by simp⟩⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Wave
