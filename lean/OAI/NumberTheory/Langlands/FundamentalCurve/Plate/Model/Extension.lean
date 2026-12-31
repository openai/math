module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Plate.Model
import OAI.NumberTheory.Langlands.FundamentalCurve.Plate.Limits
import OAI.NumberTheory.Langlands.FundamentalCurve.Plate.Unique

/-!
# Metric extension of the measurements
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Plate

open MeasureTheory Filter Topology

universe u v

namespace Model

variable {X : Type u} [Lattice X] [Ranked X] {S : Shifts X}
variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : E → X} {μ : Measure (E → ℝ)}

private def Reads (S : Shifts X) (F : E → X) (μ : Measure (E → ℝ)) (x : X)
    (f : (E → ℝ) → ℝ) : Prop :=
  ∃ p, Approx μ p f ∧ Tendsto (fun n => rdist ((p n).eval S F) x) atTop (𝓝 0)

variable (M : Model S F μ)
include M

private theorem word (p : Word E) :
    Reads S F μ (p.eval S F) p.read := by
  refine ⟨fun _ => p, ⟨M.var p, (M.var p).2.imp fun _ h _ => h, ?_⟩, ?_⟩
  · exact .of_forall fun _ => tendsto_const_nhds
  · simp only [rdist_self]; exact tendsto_const_nhds

private theorem order (p q : Word E) (h : ∀ᵐ z ∂μ, p.read z ≤ q.read z) :
    p.eval S F ≤ q.eval S F := by
  have c := M.calls q p 0
  simp only [neg_zero, S.zero, sub_zero] at c
  rw [← gap_eq_zero, c]
  apply integral_eq_zero_of_ae
  filter_upwards [h] with z hz
  exact max_eq_right (sub_nonpos.mpr hz)

private theorem occurs [RankCC X] (f) : Variable μ f ↔ ∃ x, Reads S F μ x f := by
  refine ⟨fun hf => ?_, by rintro ⟨_, _, a, -⟩; exact a.var⟩
  obtain ⟨p, a⟩ := M.dense f hf
  let := Ranked.metricSpace X
  let x n := (p n).eval S F
  have cx : CauchySeq x := by
    have lim : Tendsto (fun n : ℕ × ℕ => rdist (x n.1) (x n.2)) atTop (𝓝 0) := by
      simpa only [x, rdist, neg_zero, S.zero, sub_self, sub_zero, max_self, integral_zero,
        prod_atTop_atTop_eq, add_zero] using
        (M.limit_gap a a 0 tendsto_snd tendsto_fst).add (M.limit_gap a a 0 tendsto_fst tendsto_snd)
    refine Metric.cauchySeq_iff.mpr fun ε he => ?_
    obtain ⟨n, hn⟩ := eventually_atTop_prod_self.mp (lim.eventually (gt_mem_nhds he))
    exact ⟨n, fun i hi j hj => hn i j hi hj⟩
  obtain ⟨c, hc⟩ := a.bound
  let e r := (Word.flat (0 : E)).shift r
  have b n : x n ∈ Set.Icc ((e (-c)).eval S F) ((e c).eval S F) := by
    refine ⟨M.order _ (p n) ?_, M.order (p n) _ ?_⟩
    · filter_upwards [hc n, M.zero] with z u v
      simpa only [e, Word.read, v, zero_add] using (abs_le.mp u).1
    · filter_upwards [hc n, M.zero] with z u v
      simpa only [e, Word.read, v, zero_add] using (abs_le.mp u).2
  obtain ⟨y, _, hy⟩ := RankCC.complete ((e (-c)).eval S F) ((e c).eval S F) _ cx
    (le_principal_iff.mpr (mem_map.mpr (mem_of_superset univ_mem fun n _ => b n)))
  exact ⟨y, p, a, tendsto_iff_dist_tendsto_zero.mp hy⟩

variable (G : Geometry S)
variable {x y : X} {f g : (E → ℝ) → ℝ}

omit M [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem meas (h : Reads S F μ x f) : Measurable f := by
  obtain ⟨_, a, _⟩ := h
  exact a.var.1

private theorem law (h : Reads S F μ x f) (k : Reads S F μ y g) :
    G.law x y = μ.map (fun z => g z - f z) := by
  have := M.prob
  have m : AEMeasurable (fun z => g z - f z) μ := ((meas k).sub (meas h)).aemeasurable (μ := μ)
  obtain ⟨p, a, ha⟩ := h
  obtain ⟨q, b, hb⟩ := k
  refine ((G.displaces x y _).mp ⟨(Measure.isProbabilityMeasure_map_iff m).mpr inferInstance, ?_, fun s => ?_⟩).symm
  · obtain ⟨c, hc⟩ := a.var.2
    obtain ⟨d, hd⟩ := b.var.2
    refine ⟨d + c, (ae_map_iff m (measurableSet_le (by fun_prop) measurable_const)).mpr ?_⟩
    filter_upwards [hc, hd] with z p q
    exact (abs_sub ..).trans (add_le_add q p)
  · rw [integral_map m (by fun_prop)]
    exact tendsto_nhds_unique (S.limit_gap hb ha _) (M.limit_gap a b s tendsto_id tendsto_id)

private theorem law_zero (h : Reads S F μ x f) : G.law (F 0) x = μ.map f := by
  apply (M.law G (M.word (.flat 0)) h).trans
  apply Measure.map_congr
  filter_upwards [M.zero] with z hz
  simp only [Word.read, hz, sub_zero]

private theorem distance (h : Reads S F μ x f) (k : Reads S F μ y g) :
    G.distance y x = Real.sqrt (∫ z, (g z - f z) ^ 2 ∂μ) := by
  let := G.metric
  have m : AEMeasurable (fun z => g z - f z) μ := ((meas k).sub (meas h)).aemeasurable
  change dist y x = _
  rw [dist_comm, ← Real.sqrt_sq dist_nonneg, G.dist_sq, M.law G h k, integral_map m (by fun_prop)]

public theorem extend [RankCC X] : MeasurableFlat F G := by
  have sc : Scores F G μ :=
    ⟨M.toLinearRead, fun v => (M.law_zero G (M.word (.flat v))).symm⟩
  refine ⟨⟨μ, sc, fun _ h => Scores.unique h sc⟩, fun ν hn => ?_⟩
  obtain rfl : μ = ν := sc.unique hn
  have := M.prob
  refine ⟨{
    reads := Reads S F μ
    word := M.word
    full := M.occurs
    valuation := ?_
    law := M.law G
    approx := ?_ }⟩
  · intro x f h
    rw [← G.mean, M.law_zero G h, integral_map (meas h).aemeasurable (by fun_prop)]
  · intro x f h
    obtain ⟨p, a, _⟩ := id h
    refine ⟨p, ?_, a.error⟩
    simp_rw [M.distance G h (M.word _)]
    simpa only [Real.sqrt_zero] using a.error.sqrt

end Model
end OAI.NumberTheory.Langlands.FundamentalCurve.Plate
