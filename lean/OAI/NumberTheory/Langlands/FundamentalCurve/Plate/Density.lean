module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Plate.Model
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Approximation by expressions
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Plate

open MeasureTheory Filter Topology

universe u v

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {K : Type*} [TopologicalSpace K] [T2Space K] [CompactSpace K]

private theorem ae_seq [MeasurableSpace K] [BorelSpace K] {m : Measure K}
    [IsFiniteMeasure m] [m.WeaklyRegular]
    {I : Type*} (p : I → C(K, ℝ)) (hp : DenseRange p)
    (f : K → ℝ) (hf : MemLp f 1 m) :
    ∃ i : ℕ → I, ∀ᵐ k ∂m, Tendsto (fun n => p (i n) k) atTop (𝓝 (f k)) := by
  have dense := (ContinuousMap.toLp_denseRange ℝ m (p := 1) ℝ ENNReal.one_ne_top).comp hp
    (ContinuousMap.toLp (E := ℝ) 1 m ℝ).continuous
  obtain ⟨x, hx, tend⟩ := mem_closure_iff_seq_limit.mp (dense (hf.toLp f))
  choose i hi using hx
  have lim : TendstoInMeasure m (fun n => p (i n)) atTop f :=
    (tendstoInMeasure_of_tendsto_Lp tend).congr
      (fun n => hi n ▸ ContinuousMap.coeFn_toLp ..) hf.coeFn_toLp
  obtain ⟨ns, _, h⟩ := lim.exists_seq_tendsto_ae
  exact ⟨i ∘ ns, h⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
public theorem Word.continuous (p : Word E) : Continuous p.read := by
  induction p with
  | flat => exact continuous_apply _
  | shift _ _ h => exact h.add continuous_const
  | sup _ _ h k => exact h.max k
  | inf _ _ h k => exact h.min k

variable {z : K → E → ℝ}

private def read (cz : Continuous z) (p : Word E) : C(K, ℝ) :=
  ⟨_, p.continuous.comp cz⟩

omit [T2Space K] in
private theorem denseRead (cz : Continuous z) (inj : Function.Injective z)
    (lin : ∀ k a v, z k ((a : ℝ) • v) = a * z k v) :
    DenseRange (read cz) := by
  rw [DenseRange, dense_iff_closure_eq]
  refine ContinuousMap.sublattice_closure_eq_top _ ⟨_, .flat 0, rfl⟩ ?_ ?_ ?_
  · rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
    exact ⟨.inf p q, ContinuousMap.ext fun _ => rfl⟩
  · rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
    exact ⟨.sup p q, ContinuousMap.ext fun _ => rfl⟩
  · intro f x y
    obtain ⟨v, hv⟩ : ∃ v, z x v - z y v = f x - f y := by
      by_cases h : x = y
      · exact ⟨0, by simp [h]⟩
      have : ∃ v, z x v ≠ z y v := by
        by_contra! e
        exact h (inj (funext e))
      obtain ⟨v, d⟩ := this
      refine ⟨((f x - f y) / (z x v - z y v)) • v, ?_⟩
      rw [lin, lin, ← mul_sub, div_mul_cancel₀ _ (sub_ne_zero.mpr d)]
    refine ⟨_, ⟨.shift (.flat v) (f x - z x v), rfl⟩, add_sub_cancel .., ?_⟩
    change z y v + _ = _
    linarith

omit [NormedSpace ℝ E] in
private theorem clipped {μ : Measure (E → ℝ)} {f : (E → ℝ) → ℝ} (hf : Variable μ f)
    (zero : ∀ᵐ w ∂μ, w 0 = 0)
    (p : ℕ → Word E) (hp : ∀ᵐ w ∂μ, Tendsto (fun n => (p n).read w) atTop (𝓝 (f w))) :
    ∃ q, Approx μ q f := by
  obtain ⟨c, hc⟩ := hf.2
  let q n := ((p n).sup (.shift (.flat 0) (-c))).inf (.shift (.flat 0) c)
  refine ⟨q, hf, ⟨c, fun n => ?_⟩, ?_⟩
  · filter_upwards [zero, hc] with w h0 h
    obtain ⟨l, r⟩ := abs_le.mp h
    simp only [q, Word.read, h0, zero_add, abs_le]
    exact ⟨le_min (le_max_right ..) (l.trans r), min_le_right ..⟩
  · filter_upwards [zero, hc, hp] with w h0 h t
    obtain ⟨l, r⟩ := abs_le.mp h
    simp only [q, Word.read, h0, zero_add]
    simpa only [max_eq_left l, min_eq_left r] using
      (t.max (tendsto_const_nhds (x := -c))).min (tendsto_const_nhds (x := c))

public theorem density [MeasurableSpace K] [BorelSpace K]
    (m : Measure K) [IsFiniteMeasure m] [m.Regular]
    (cz : Continuous z) (inj : Function.Injective z)
    (lin : ∀ k a v, z k ((a : ℝ) • v) = a * z k v)
    (zero : ∀ᵐ w ∂(m.map z), w 0 = 0)
    (f) (hf : Variable (m.map z) f) :
    ∃ p, Approx (m.map z) p f := by
  have hz : Measurable z := Measurable.of_eval fun v =>
    ((continuous_apply v).comp cz).measurable
  obtain ⟨c, hc⟩ := hf.2
  have lp : MemLp (f ∘ z) 1 m :=
    .of_bound (hf.1.comp hz).aestronglyMeasurable c (ae_of_ae_map hz.aemeasurable hc)
  obtain ⟨p, hp⟩ := ae_seq _ (denseRead cz inj lin) _ lp
  refine clipped hf zero p ((ae_map_iff hz.aemeasurable ?_).mpr hp)
  conv => arg 1; arg 1; ext x; rw [tendsto_iff_dist_tendsto_zero]
  exact measurableSet_tendsto _ (fun n => (p n).measurable.dist hf.1)

end OAI.NumberTheory.Langlands.FundamentalCurve.Plate
