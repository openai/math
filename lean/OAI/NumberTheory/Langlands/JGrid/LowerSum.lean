module

public import OAI.NumberTheory.Langlands.JGrid.Grid
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Lower sums

For grid applications one often knows *locally*, around almost every point, how to
justify paying any price density strictly below the desired integrand. The theorem
`JGrid.Fine.lower_sum` packages this: it turns the local property into a finite collection
of price densities validated on individual cells. Their total mass (charging only on
cores) asymptotically reaches or exceeds the integral.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal

namespace JGrid

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  {μ : Measure X}

section Step

variable (D : JGrid μ) {E : Type*}

section
variable [AddCommMonoid E] (c : D.ι → E) {x : X}

/-- Step function with values `c i` on cores; zero elsewhere. -/
def step : X → E :=
  fun x ↦ ∑ i, (D.core i).indicator (fun _ ↦ c i) x

theorem step_of_mem {i} (hx : x ∈ D.core i) : D.step c x = c i := by
  rw [step, Finset.sum_eq_single_of_mem i (Finset.mem_univ i), indicator_of_mem hx]
  intro j _ hne
  exact indicator_of_notMem (fun h ↦ disjoint_left.mp (D.disjoint_core hne) h hx) _

theorem step_of_notMem (hx : ∀ i, x ∉ D.core i) : D.step c x = 0 :=
  Finset.sum_eq_zero fun i _ ↦ indicator_of_notMem (hx i) _

theorem step_cases {P : E → Prop} (hh : ∀ i, x ∈ D.core i → P (c i))
    (hz : (∀ i, x ∉ D.core i) → P 0) : P (D.step c x) := by
  by_cases h : ∃ i, x ∈ D.core i
  · obtain ⟨i, hi⟩ := h
    rw [D.step_of_mem c hi]
    exact hh i hi
  · push Not at h
    rw [D.step_of_notMem c h]
    exact hz h

end

variable [IsFiniteMeasureOnCompacts μ] [NormedAddCommGroup E]

private theorem integrable_core (i) (e : E) :
    Integrable ((D.core i).indicator (fun _ ↦ e)) μ :=
  (integrable_indicator_iff (D.jordanSet_core i).measurableSet).mpr
    (integrableOn_const (D.jordanSet_core i).measure_lt_top.ne)

theorem integrable_step (c : D.ι → E) : Integrable (D.step c) μ :=
  integrable_finsetSum _ (fun i _ ↦ D.integrable_core i (c i))

theorem integral_step [NormedSpace ℝ E] [CompleteSpace E] (c : D.ι → E) :
    ∫ x, D.step c x ∂μ = ∑ i, μ.real (D.core i) • c i := by
  unfold step
  rw [integral_finsetSum _ (fun i _ ↦ D.integrable_core i (c i))]
  exact Finset.sum_congr rfl fun i _ ↦
    integral_indicator_const _ (D.jordanSet_core i).measurableSet

end Step

private theorem select_price (p : ℝ≥0 → Prop) (a : ℕ → ℝ) (n : ℕ) :
    ∃ c : ℝ≥0, (c ≠ 0 → p c) ∧
      ∀ m ≤ n, (∃ b : ℝ≥0, a m < b ∧ p b) → a m < c := by
  let S := {m | m ≤ n ∧ ∃ b : ℝ≥0, a m < b ∧ p b}
  by_cases h : S.Nonempty
  · obtain ⟨m, ⟨_, c, hc, hp⟩, hm⟩ :=
      exists_max_image S a ((finite_Iic n).subset (fun _ h ↦ h.1)) h
    exact ⟨c, fun _ ↦ hp, fun k hk h ↦ (hm k ⟨hk, h⟩).trans_lt hc⟩
  · exact ⟨0, fun hn ↦ absurd rfl hn, fun k hk he ↦ (h ⟨k, hk, he⟩).elim⟩

/-- Achieve lower sums with any locally achievable predicate on prices.

A price `c i` is applied to the little core only, but can have been validated e.g. on
the full cell, even its closure. No closedness of the validation relation is needed.
One may then drop the zero-price cells.
-/
theorem Fine.lower_sum [IsFiniteMeasureOnCompacts μ] {D : ℕ → JGrid μ} (hD : Fine D)
    {f : X → ℝ} (hf : Integrable f μ)
    (P : (n : ℕ) → (D n).ι → ℝ≥0 → Prop)
    (hP : ∀ᵐ x ∂μ, ∀ b : ℝ≥0, b < f x → ∀ᶠ n in atTop,
      ∀ i, x ∈ (D n).core i → ∃ c, b < c ∧ P n i c)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ c : (D n).ι → ℝ≥0, (∀ i, c i ≠ 0 → P n i (c i)) ∧
      (∫ x, f x ∂μ) - ε < ∑ i, μ.real ((D n).core i) * (c i : ℝ) := by
  obtain ⟨a, ha⟩ := TopologicalSpace.exists_dense_seq ℝ
  choose c hc hc' using fun n i ↦ select_price (P n i) a n
  let g (n : ℕ) : X → ℝ := (D n).step (fun i ↦ c n i)
  have hg (n) : Integrable (g n) μ := (D n).integrable_step _
  have hg₀ (n x) : 0 ≤ g n x :=
    (D n).step_cases _ (P := (0 ≤ ·)) (fun i _ ↦ (c n i).2) (fun _ ↦ le_rfl)
  have hlim : Tendsto (fun n ↦ ∫ x, (f ⊓ g n) x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence _
      (fun n ↦ (hf.inf (hg n)).aestronglyMeasurable) hf.norm ?_ ?_
    · intro n
      exact Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        exact abs_le.mpr ⟨le_inf (neg_abs_le _) (le_trans (neg_nonpos.mpr (abs_nonneg _))
          (hg₀ n x)), le_trans inf_le_left (le_abs_self _)⟩
    · filter_upwards [hP, hD.ae_cover] with x hx hc
      change Tendsto (fun n ↦ f x ⊓ g n x) _ _
      refine tendsto_order.mpr ⟨fun y hy ↦ ?_, fun y hy ↦
        Eventually.of_forall fun n ↦ lt_of_le_of_lt inf_le_left hy⟩
      rcases lt_or_ge y 0 with h | h
      · exact Eventually.of_forall fun n ↦ lt_min hy (h.trans_le (hg₀ n x))
      obtain ⟨_, ⟨m, rfl⟩, hm, hm'⟩ := Dense.exists_between ha hy
      filter_upwards [hc, eventually_ge_atTop m, hx ⟨a m, h.trans hm.le⟩ hm'] with n hn hn' hx'
      obtain ⟨i, hi⟩ := hn
      apply lt_min hy
      dsimp only [g]
      rw [(D n).step_of_mem _ hi]
      exact hm.trans (hc' n i m hn' (hx' i hi))
  filter_upwards [hlim.eventually (lt_mem_nhds (sub_lt_self _ hε))] with n hn
  refine ⟨c n, hc n, hn.trans_le ?_⟩
  have h := integral_mono (hf.inf (hg n)) (hg n) inf_le_right
  exact h.trans_eq ((D n).integral_step _)

end JGrid

end OAI.NumberTheory.Langlands
