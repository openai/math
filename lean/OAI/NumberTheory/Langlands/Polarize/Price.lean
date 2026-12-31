module

public import OAI.NumberTheory.Langlands.Polarize.Curve
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Order.Monotone

/-!
# Polarizing a family at controlled price

Paper 2, substitute for probabilistic argument in `fc:Q:price`.
Choose a threshold avoiding jumps in the integral of the last-peak
location. The error estimate comparing locations at two nearby thresholds
then gives small mean error. No need to track fiberwise uniqueness.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Polarize

open MeasureTheory Set Filter Topology

local notation "I" => Icc (0 : ℝ) 1

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- At some threshold between a and b one can achieve arbitrarily small mean prefix
error with cost < B. The prefix used as target has length equal to the last peak location
(for each point of X). Mean bound via integrable majorants. -/
theorem price (μ : Measure X) [IsFiniteMeasure μ] {p : X → List Bool → ℝ → ℝ}
    (hp : ∀ z, IsCurve (p z)) (hc : ∀ x ∈ I, Continuous (fun z => p z [] x))
    {cost : List Bool → ℝ} (hn : ∀ w, 0 ≤ cost w)
    (he : ∀ w, cost (true :: w) + cost (false :: w) ≤ 2 * cost w)
    {a b B : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (hB : cost [] < (b - a) * B) :
    ∃ q ∈ Ioo a b, ∀ ε > (0 : ℝ), ∃ w e, cost w < B ∧
      (∀ z, error (p z w) (last (p z []) q) ≤ e z) ∧ Integrable e μ ∧ (∫ z, e z ∂μ) < ε := by
  let t s z := last (p z []) s
  have hi s : Integrable (t s) μ := by
    have hs z := (hp z).slopes []
    refine (integrable_const (1 : ℝ)).mono'
      (last_usc hs hc s).measurable.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    have h : t s z ∈ I := ((hs z).peak s).mem
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]
    exact h.2
  let g s := ∫ z, t s z ∂μ
  have anti : Antitone g := fun _ _ le =>
    integral_mono (hi _) (hi _) (fun z => ((hp z).slopes []).anti le)
  obtain ⟨q, hq, good, w, hw, hlo, hhi⟩ :=
    threshold hn he ha hab hb hB anti.countable_not_continuousAt
  have hcont : ContinuousAt g q := not_not.mp good
  refine ⟨q, hq, fun ε hε => ?_⟩
  obtain ⟨s, hs, hgs⟩ : ∃ s ∈ Ioo a q, g s < g q + ε := by
    have ev := hcont.eventually (gt_mem_nhds (lt_add_of_pos_right (g q) hε))
    exact ((show ∀ᶠ x in 𝓝[<] q, x ∈ Ioo a q from Ioo_mem_nhdsLT hq.1).and
      (ev.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨u, hu, hgu⟩ : ∃ u ∈ Ioo q b, g s - ε < g u := by
    have ev := hcont.eventually (lt_mem_nhds (sub_lt_iff_lt_add.mpr hgs))
    exact ((show ∀ᶠ x in 𝓝[>] q, x ∈ Ioo q b from Ioo_mem_nhdsGT hq.2).and
      (ev.filter_mono nhdsWithin_le_nhds)).exists
  have hsm : s ∈ I := ⟨ha.trans hs.1.le, (hs.2.trans hq.2).le.trans hb⟩
  have hum : u ∈ I := ⟨ha.trans (hq.1.trans hu.1).le, hu.2.le.trans hb⟩
  let d n := 1 - updates (w n) u + updates (w n) s
  have lim : Tendsto (fun n => μ.real univ * d n + (g s - g u)) atTop (𝓝 (g s - g u)) := by
    simpa using ((((hhi u hum hu.1).const_sub 1).add (hlo s hsm hs.2)).const_mul
      (μ.real univ)).add_const (g s - g u)
  obtain ⟨n, hsmall⟩ := (lim.eventually
    (gt_mem_nhds (show g s - g u < ε from sub_lt_comm.mp hgu))).exists
  refine ⟨w n, fun z => d n + (t s z - t u z), hw n,
    fun z => (hp z).error_le hsm hum hs.2.le hu.1.le _,
    (integrable_const _).add ((hi s).sub (hi u)), ?_⟩
  rw [integral_add (integrable_const _) ((hi s).sub' (hi u)), integral_sub (hi s) (hi u),
    integral_const]
  exact hsmall

end OAI.NumberTheory.Langlands.Polarize
