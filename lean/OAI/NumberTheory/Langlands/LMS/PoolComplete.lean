module

public import OAI.NumberTheory.Langlands.LMS.PoolMetric

/-!
# Completeness of the aggregation

Along a fast Cauchy sequence adjacent distances are summable almost everywhere,
by integrating squared distances. Its almost sure limit works by Fatou.
-/

public section

namespace OAI.NumberTheory.Langlands.LMS

open MeasureTheory Filter

open Topology

namespace Average

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {a : ℕ → ℝ} {f : ℕ → Ω → ℝ}

lemma lintegral_ofReal {b} {g : Ω → ℝ} (h : Average μ b g) (hn : ∀ i, 0 ≤ g i) :
    ∫⁻ i, ENNReal.ofReal (g i) ∂μ = ENNReal.ofReal b := by
  rw [← h.integral_eq]
  exact (ofReal_integral_eq_lintegral_ofReal h.integrable (.of_forall hn)).symm

lemma ae_summable (h : ∀ n, Average μ (a n) (f n))
    (hn : ∀ n i, 0 ≤ f n i) (ha : Summable a) :
    ∀ᵐ i ∂μ, Summable (fun n => f n i) := by
  have m (n) : AEMeasurable (fun i => ENNReal.ofReal (f n i)) μ :=
    (h n).integrable.aemeasurable.ennreal_ofReal
  have an (n) : 0 ≤ a n := by rw [← (h n).integral_eq]; exact integral_nonneg (hn n)
  have hi : ∫⁻ i, ∑' n, ENNReal.ofReal (f n i) ∂μ ≠ ⊤ := by
    rw [lintegral_tsum m]
    simp_rw [fun n => (h n).lintegral_ofReal (hn n)]
    rw [← ENNReal.ofReal_tsum_of_nonneg an ha]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum m) hi] with i hi
  simpa only [ENNReal.toReal_ofReal (hn _ i)] using ENNReal.summable_toReal hi.ne

lemma limit_bound (h : ∀ n, Average μ (a n) (f n)) (hn : ∀ n i, 0 ≤ f n i)
    {b : ℝ} (hb : 0 ≤ b) (ha : ∀ᶠ n in atTop, a n ≤ b)
    {g : Ω → ℝ} (hg : ∀ᵐ i ∂μ, Tendsto (fun n => f n i) atTop (𝓝 (g i))) :
    Integrable g μ ∧ ∫ i, g i ∂μ ≤ b := by
  have gn : 0 ≤ᵐ[μ] g :=
    hg.mono fun i hi => ge_of_tendsto' hi fun n => hn n i
  have he : ∫⁻ i, ENNReal.ofReal (g i) ∂μ ≤ ENNReal.ofReal b := calc
    _ = ∫⁻ i, liminf (fun n => ENNReal.ofReal (f n i)) atTop ∂μ :=
      lintegral_congr_ae <| hg.mono fun _ hi => ((ENNReal.continuous_ofReal.tendsto _).comp hi).liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ i, ENNReal.ofReal (f n i) ∂μ) atTop :=
      lintegral_liminf_le' fun n => (h n).integrable.aemeasurable.ennreal_ofReal
    _ ≤ _ := liminf_le_of_frequently_le <| Eventually.frequently <|
      ha.mono fun n hle => ((h n).lintegral_ofReal (hn n)).le.trans
        (ENNReal.ofReal_le_ofReal hle)
  have gi : Integrable g μ :=
    ⟨aestronglyMeasurable_of_tendsto_ae _ (fun n => (h n).integrable.1) hg,
      (hasFiniteIntegral_iff_ofReal gn).mpr (he.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal gi gn] at he
  exact ⟨gi, (ENNReal.ofReal_le_ofReal_iff hb).mp he⟩

end Average

namespace Pool.Pt

variable {C : Ac} [Tensor C] [Rows C] {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {L : Ω → LMS C}
  {P : Pool μ L} {A B : Row C} {x y : P.Pt A} {z : P.Pt B}
  {f g : (i : Ω) → L i A} {k : (i : Ω) → L i B}

variable {u : ℕ → P.Pt A} {r : ℕ → ℝ}

private theorem ae_cauchy_rep
    (hr : ∀ n, 0 < r n) (hs : Summable r)
    (hu : ∀ n, dist (u n) (u (n+1)) ≤ r n) :
    ∀ᵐ i ∂μ, CauchySeq (fun n => (u n).rep i) := by
  have ha : Summable (fun n => dist (u n) (u (n+1)) ^ 2 / r n) := by
    refine hs.of_nonneg_of_le (fun n => div_nonneg (sq_nonneg _) (hr n).le) fun n => ?_
    rw [div_le_iff₀ (hr n), ← sq]
    exact pow_le_pow_left₀ dist_nonneg (hu n) 2
  have h := Average.ae_summable
    (fun n => (avg_dist_sq (u n) (u (n+1))).div_const (r n))
    (fun n _ => div_nonneg (sq_nonneg _) (hr n).le) ha
  filter_upwards [h] with i hi
  refine cauchySeq_of_dist_le_of_summable _ (fun n => ?_) (hi.add hs)
  dsimp
  rw [← sub_le_iff_le_add, le_div_iff₀ (hr n)]
  generalize dist ((u n).rep i) _ = d
  nlinarith [sq_nonneg (d - r n)]

private theorem lim_integrable
    (hf : ∀ᵐ i ∂μ, Tendsto (fun n => (u n).rep i) atTop (𝓝 (f i)))
    {b : ℝ} (hb : ∀ n, dist (u n) 0 ≤ b) :
    Integrable (fun i => dist (f i) 0 ^ 2) μ :=
  (Average.limit_bound
    (fun n => (u n).matches_rep.avg_dist_sq (matches_zero P A))
    (fun _ _ => sq_nonneg _) (sq_nonneg b)
    (.of_forall fun n => pow_le_pow_left₀ dist_nonneg (hb n) 2)
    (hf.mono fun _ hi => (hi.dist tendsto_const_nhds).pow 2)).1

instance : CompleteSpace (P.Pt A) := by
  let r (n : ℕ) := (1/2 : ℝ)^n
  have hr n : 0 < r n := by unfold r; positivity
  have hs : Summable r := summable_geometric_two
  refine Metric.complete_of_convergent_controlled_sequences r hr fun u hu => ?_
  let f (i) := limUnder atTop (fun n => (u n).rep i)
  have hf : ∀ᵐ i ∂μ, Tendsto (fun n => (u n).rep i) atTop (𝓝 (f i)) :=
    (ae_cauchy_rep hr hs (fun n => (hu n n (n+1) le_rfl n.le_succ).le)).mono
      fun _ hi => hi.tendsto_limUnder
  have hf' := P.closed (fun n => (u n).mem) hf (lim_integrable hf fun n =>
    (dist_triangle _ (u 0) _).trans
      (add_le_add_left (hu 0 n 0 n.zero_le le_rfl).le _))
  use pack hf'
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hs.tendsto_atTop_zero
  apply le_of_sq_le_sq _ (hr n).le
  rw [← ((u n).matches_rep.avg_dist_sq (matches_pack hf')).integral_eq]
  exact (Average.limit_bound
    (fun m => avg_dist_sq (u n) (u m)) (fun _ _ => sq_nonneg _) (sq_nonneg _)
    ((eventually_ge_atTop n).mono fun m hm =>
      pow_le_pow_left₀ dist_nonneg (hu n n m le_rfl hm).le 2)
    (hf.mono fun _ hi => (tendsto_const_nhds.dist hi).pow 2)).2

end Pool.Pt

end OAI.NumberTheory.Langlands.LMS
