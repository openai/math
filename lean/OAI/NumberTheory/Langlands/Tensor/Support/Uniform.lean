module

public import OAI.NumberTheory.Langlands.Tensor.Support.Measurable
public import Mathlib.MeasureTheory.Measure.Support
import OAI.NumberTheory.Langlands.Tensor.Support.ResultsTransfer

/-! Bumps and uniform lower bounds on probabilities. -/

noncomputable section
public section

namespace OAI.NumberTheory.Langlands.Tensor.Support

open Finset MeasureTheory Filter
open scoped Classical Topology

universe u v w

variable {ι : Type u} [Fintype ι] {Ω : Type v} [MeasurableSpace Ω] {T : Tests ι}
  {B ε : ℝ} (P : Model T Ω)

lemma measurable_ball (x : ι → ℝ) :
    MeasurableSet {ω | dist (P.read ω) x < ε} :=
  measurableSet_lt ((Measurable.of_eval (f := P.read) P.meas_read).dist measurable_const)
    measurable_const

private def bump (ε : ℝ) (x y : ι → ℝ) : ℝ :=
  max 0 (min 1 (ε - dist y x))

private lemma cont (x : ι → ℝ) : Continuous (bump ε x) := by
  unfold bump; fun_prop

private lemma b0 (x y : ι → ℝ) : 0 ≤ bump ε x y := le_max_left ..

private lemma b1 (x y : ι → ℝ) : bump ε x y ≤ 1 := max_le zero_le_one (min_le_left ..)

private lemma intBump (x : ι → ℝ) :
    Integrable (fun ω => bump ε x (P.read ω)) P.law := by
  have m := (cont (ε := ε) x).measurable.comp (Measurable.of_eval (f := P.read) P.meas_read)
  exact .of_bound m.aestronglyMeasurable 1 (.of_forall fun ω =>
    abs_le.mpr ⟨(by norm_num : -(1 : ℝ) ≤ 0).trans (b0 ..), b1 ..⟩)

private lemma bound (x : ι → ℝ) :
    (∫ ω, bump ε x (P.read ω) ∂P.law) ≤ P.law.real {ω | dist (P.read ω) x < ε} := by
  have m := measurable_ball (ε := ε) P x
  rw [← integral_indicator_one m]
  apply integral_mono (intBump ..) ((integrable_const (1 : ℝ)).indicator m)
  intro ω
  simp only [Set.indicator, Set.mem_ofPred_eq]
  split
  · exact b1 ..
  · exact max_le le_rfl ((min_le_right ..).trans (sub_nonpos.mpr (by order)))

variable [TopologicalSpace Ω]

private lemma positive (c : Continuous P.read) (hε : 0 < ε)
    (x : Ω) (hx : x ∈ P.law.support) :
    0 < ∫ ω, bump ε (P.read x) (P.read ω) ∂P.law := by
  apply (integral_pos_iff_support_of_nonneg (fun _ => b0 ..) (intBump ..)).mpr
  apply (Measure.mem_support_iff_forall x).mp hx
  exact ((cont _).comp c).continuousAt.eventually_ne (by simp [bump, hε])

/-- Finding simultaneous readings with probability bounded below uniformly. -/
lemma uniform [CompactSpace Ω] (c : Continuous P.read) (cap : P.capped B)
    (hε : 0 < ε) :
    ∃ (l : Finset (Measurement ι)), ∃ δ : ℝ, 0 < δ ∧
      ∀ {V : Type w} [MeasurableSpace V] (R : Model T V), R.capped B →
      (∀ q ∈ l, |R.mean q - P.mean q| < δ) →
      ∀ x ∈ P.law.support, δ ≤ R.law.real {ω | dist (R.read ω) (P.read x) < ε} := by
  refine IsCompact.induction_on P.law.isClosed_support.isCompact ?_ ?_ ?_ ?_
  · exact ⟨∅, 1, zero_lt_one, fun _ _ _ _ h => h.elim⟩
  · rintro s t st ⟨l, d, hd, h⟩
    exact ⟨l, d, hd, fun R hr cl x hx => h R hr cl x (st hx)⟩
  · rintro s t ⟨l, d, hd, h⟩ ⟨l', d', hd', h'⟩
    refine ⟨l ∪ l', min d d', lt_min hd hd', ?_⟩
    rintro V _ R hr cl x (hx|hx)
    · refine (min_le_left ..).trans (h R hr ?_ x hx)
      exact fun q hq => (cl q (mem_union_left _ hq)).trans_le (min_le_left ..)
    · refine (min_le_right ..).trans (h' R hr ?_ x hx)
      exact fun q hq => (cl q (mem_union_right _ hq)).trans_le (min_le_right ..)
  · intro x hx
    refine ⟨{y | dist (P.read x) (P.read y) < ε / 2},
      mem_nhdsWithin_of_mem_nhds ((isOpen_lt (continuous_const.dist c) continuous_const).mem_nhds
        (by simpa using half_pos hε)), ?_⟩
    have pos := positive P c (half_pos hε) x hx
    have ap := Approx.readings T B (cont (ε := ε / 2) (P.read x))
    obtain ⟨l, d, hd, H⟩ := Approx.transfer.{u,v,w} P ap cap (intBump ..) (half_pos pos)
    refine ⟨l, _, lt_min hd (half_pos pos), ?_⟩
    intro V _ R hr cl y hy
    have t := abs_lt.mp (H R hr
      (fun q hq => (cl q hq).trans_le (min_le_left ..)) (intBump ..)) |>.1
    apply (min_le_right ..).trans
    calc
      _ ≤ ∫ ω, bump (ε / 2) (P.read x) (R.read ω) ∂R.law := by
        unfold Model.read at t ⊢
        linarith only [t]
      _ ≤ _ := bound _ _
      _ ≤ _ := by
        refine measureReal_mono ?_
        intro ω h
        exact (dist_triangle _ (P.read x) _).trans_lt
          ((add_lt_add h hy).trans_eq (add_halves _))

end OAI.NumberTheory.Langlands.Tensor.Support
