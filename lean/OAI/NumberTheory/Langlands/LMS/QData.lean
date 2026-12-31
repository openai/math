module

public import OAI.NumberTheory.Langlands.BTBasic
public import OAI.NumberTheory.Langlands.LMS.AggregateAPI
public import OAI.NumberTheory.Langlands.LMS.DeterminationAPI
import OAI.NumberTheory.Langlands.LMS.AggregateTransfer
import OAI.NumberTheory.Langlands.LMS.Subsystem

/-!
# Some aids for interpreting the inputs of relative realization (Q:realize)

Two independent notes:
* Window laws for the full tight system (`LMS`) from laws in scalar windows.
* Aggregation: existence in the exactly-generated sense, and grading a.e.
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.LMS

/-!
## Getting the last two axioms of `LMS` from in-bounds identities

Here X, Y would be two rows and Z the direct sum row (X with itself for the shear).
We assume across the *full* tight spaces the basic metric and valuation rules.
In particular sum is a weighted-product isometry: so continuous, and in each
variable separately a similarity of ratio the square root of the rank fraction;
preserves lattice operations, shifts and origins, hence chopping.
-/

section
variable {X Y Z : Type*}
  [Zero X] [Lattice X] [Ranked X] [BT X] [MetricSpace X]
  [Zero Y] [Lattice Y] [Ranked Y] [BT Y] [MetricSpace Y] [BTMetric Y]
  [Lattice Z] [Ranked Z] [BT Z] [MetricSpace Z] [BTMetric Z]

/-- The window-law hypothesis: a point between splits sharing the same right-hand
component must itself be split with that right-hand component, all inside scalar
bounds. E.g., there its left-hand component can be taken to be the left projection. -/
theorem sum_interval_of_bound [Zero Z] [CompleteSpace X] (s : X → Y → Z)
    (hc : ∀ x y r, chop 0 (s x y) r = s (chop 0 x r) (chop 0 y r))
    {a b : ℝ} (ha : 0 < a)
    (hl : ∀ x x' y, dist (s x y) (s x' y) = a * dist x x')
    (hr : ∀ x y y', dist (s x y) (s x y') = b * dist y y')
    (hwin : ∀ {x x' y z}, IsScalarBound 0 x → IsScalarBound 0 x' →
      IsScalarBound 0 y → IsScalarBound 0 z → s x y ≤ z → z ≤ s x' y → ∃ w, z = s w y)
    {x x' y z} (h₁ : s x y ≤ z) (h₂ : z ≤ s x' y) : ∃ w, z = s w y := by
  have hal : AntilipschitzWith ⟨a⁻¹, by positivity⟩ (s · y) :=
    .of_le_mul_dist fun p q => by
      change _ ≤ a⁻¹ * _
      rw [hl, inv_mul_cancel_left₀ ha.ne']
  have hli : LipschitzWith ⟨a, ha.le⟩ (s · y) :=
    .of_dist_le_mul fun p q => (hl p q y).le
  have hw (t : ℝ) : ∃ w, chop 0 z t = s w (chop 0 y t) :=
    hwin (isScalarBound_chop ..) (isScalarBound_chop ..) (isScalarBound_chop ..)
      (isScalarBound_chop ..) ((hc ..).ge.trans (chop_mono 0 t h₁))
      ((chop_mono 0 t h₂).trans (hc ..).le)
  choose w hw using hw
  have ht : Tendsto (fun t => s (w t) y) atTop (𝓝 z) := by
    apply (tendsto_chop 0 z).congr_dist
    simp_rw [hw, hr]
    simpa only [mul_zero] using
      (tendsto_iff_dist_tendsto_zero.mp (tendsto_chop 0 y)).const_mul b
  obtain ⟨p, hp⟩ := (hal.isClosed_range hli.uniformContinuous).mem_of_tendsto ht
    (Eventually.of_forall fun _ => ⟨_, rfl⟩)
  exact ⟨p, hp.symm⟩

/-- Use the window join-with-shear identity. -/
theorem gap_shear_of_bound [BTMetric X] (s : X → X → Z) (f : Z → Z)
    (hr : ∀ x y, rk (s x y) = (rk x + rk y) / 2)
    (hs : Continuous (fun p : X × X => s p.1 p.2)) (hf : Continuous f)
    (hwin : ∀ {x y}, IsScalarBound 0 x → IsScalarBound 0 y →
      f (s x y) ⊔ s x y = s x (x ⊔ y))
    (x y : X) : 2 * gap (f (s x y)) (s x y) = gap x y := by
  suffices ∀ p : X × X, 2 * gap (f (s p.1 p.2)) (s p.1 p.2) = gap p.1 p.2 from this (x, y)
  intro p
  refine ((dense_isScalarBound 0).prod (dense_isScalarBound 0)).induction ?_ ?_ p
  · intro p hp
    rw [gap_eq, gap_eq, hwin hp.1 hp.2, hr, hr]
    ring
  · exact isClosed_eq (continuous_const.mul
      (BTMetric.continuous_gap.comp ((hf.comp hs).prodMk hs))) BTMetric.continuous_gap

end

/-! ## Aggregates -/

universe u v

theorem exists_generated_aggregate
    {C : Ac.{max u v}} [Tensor C] [Rows C]
    {Ω : Type v} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [HaveAggregation.{u,v}] [RelTheory.{max u v}]
    {L : Ω → LMS C} {P} (h : AggregateInputs μ L P) :
    ∃ (S : LMS C) (d : Disintegration S μ L),
      (∀ {A f}, P A f → d.Represents f) ∧
      S.Generates (fun {A} x => ∃ f, P A f ∧ d.Rel x f) := by
  obtain ⟨T, d, hd⟩ := exists_aggregate.{u,v} h
  let U := T.span (fun {A} x => ∃ f, P A f ∧ d.Rel x f)
  refine ⟨U.system, d.pull U.incl, ?_, span_generates _⟩
  intro A f hf
  obtain ⟨x, hx⟩ := hd hf
  have hU : U.has x := span_has ⟨f, hf, hx⟩
  exact ⟨⟨x, hU⟩, hx⟩

theorem Disintegration.rep_grading {C : Ac} [Tensor C] [Rows C]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : LMS C} {L : Ω → LMS C}
    (d : Disintegration S μ L) {A B : Row C} (h : A.Same B) (z : S h.sum) :
    ∀ᵐ i ∂μ, d.rep (S.proj h z) i = (L i).proj h (d.rep z i) ∧
      d.rep (S.rest h z) i = (L i).rest h (d.rep z i) := by
  obtain ⟨a, y, hlo⟩ := S.exists_sum_le h z
  obtain ⟨x, b, hhi⟩ := S.exists_sum_ge h z
  have sm (x : S A) (y : S B) := (d.rel_rep x).sum (d.rel_rep y) h
  have hz := d.rel_rep z
  filter_upwards [
    ((sm _ _).le_iff hz).mp hlo,
    (hz.le_iff (sm _ _)).mp hhi,
    ((hz.sup (sm a b)).eq_iff (sm _ _)).mp (S.sup_sum_cut h hlo hhi),
    ((hz.inf (sm a b)).eq_iff (sm _ _)).mp (S.inf_sum_cut h hlo hhi)]
    with i h₁ h₂ hp hr
  rw [(L i).sup_sum_cut h h₁ h₂, sum_inj] at hp
  rw [(L i).inf_sum_cut h h₁ h₂, sum_inj] at hr
  exact ⟨hp.1.symm, hr.2.symm⟩

end OAI.NumberTheory.Langlands.LMS
