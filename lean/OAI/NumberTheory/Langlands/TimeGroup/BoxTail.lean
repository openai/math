module

public import OAI.NumberTheory.Langlands.TimeGroup.LogCost
public import OAI.NumberTheory.Langlands.TimeGroup.Unlambda
import OAI.NumberTheory.Langlands.TimeGroup.BoxLie
import OAI.NumberTheory.Langlands.LieInstance

/-! Boxes, kernels, and their tails. -/

public section

namespace OAI.NumberTheory.Langlands.TimeGroup

open Langlands

open _root_.MeasureTheory

variable {K G : Type*} [Group K] [TopologicalSpace K] [Group G] [TopologicalSpace G]
  (p : K →ₜ* G) (T r : ℝ)

/-- Bounded time, outside a box. -/
@[expose] def boxTail : Set (TimeGroup K) :=
  {z | |z.1.toAdd| ≤ T ∧ map p z ∉ expBox r}

/-- Bounded time, outside the kernel. -/
@[expose] def kernelTail : Set (TimeGroup K) :=
  {z | |z.1.toAdd| ≤ T ∧ map p z ≠ 1}

omit [TopologicalSpace K] in
private lemma time_conj (z x : TimeGroup K) : (z*x*z⁻¹).1 = x.1 := by
  change _ * _ * _ = _
  simp [mul_comm z.1]

lemma conj_mem_kernelTail (z x) : z*x*z⁻¹ ∈ kernelTail p T ↔ x ∈ kernelTail p T := by
  simp only [kernelTail, Set.mem_ofPred_eq, time_conj, map_mul, map_inv]
  simp

variable [IsCompactLie G]

lemma conj_mem_boxTail (z x) : z*x*z⁻¹ ∈ boxTail p T r ↔ x ∈ boxTail p T r := by
  simp only [boxTail, Set.mem_ofPred_eq, time_conj, map_mul, map_inv, conj_mem_expBox]

lemma boxTail_subset {r} (hr : 0 ≤ r) : boxTail p T r ⊆ kernelTail p T :=
  fun _ hz ↦ ⟨hz.1, fun h ↦ hz.2 (h ▸ one_mem_expBox hr)⟩

variable [MeasurableSpace K] [BorelSpace K]

lemma measurableSet_boxTail : MeasurableSet (boxTail p T r) :=
  ((isClosed_le continuous_fst.toAdd.abs continuous_const).measurableSet).inter
    ((isClosed_expBox _).preimage (map_continuous (map p))).measurableSet.compl

lemma measurableSet_kernelTail : MeasurableSet (kernelTail p T) :=
  ((isClosed_le continuous_fst.toAdd.abs continuous_const).measurableSet).inter
    (isClosed_singleton.preimage (map_continuous (map p))).measurableSet.compl

open scoped ENNReal in
private lemma density {μ : Measure (TimeGroup K)} (f : TimeGroup K → ℝ≥0∞) (c : ℝ)
    (hf : ∀ z, |z.1.toAdd| ≤ T → f z ≤ ENNReal.ofReal c)
    (h : LogCost (fun r ↦ μ (boxTail p T r))) :
    LogCost (fun r ↦ μ.withDensity f (boxTail p T r)) := by
  refine (h.mul (c := ENNReal.ofReal c) ENNReal.ofReal_lt_top).mono fun r _ _ ↦ ?_
  rw [withDensity_apply _ (measurableSet_boxTail ..), ← setLIntegral_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (measurableSet_boxTail ..)] with z hz
  exact hf z hz.1

lemma logCost_lambda (μ : Measure (TimeGroup K)) :
    LogCost (fun r ↦ lambda μ (boxTail p T r)) ↔ LogCost (fun r ↦ μ (boxTail p T r)) := by
  constructor
  · intro h
    rw [← unlambda_lambda μ]
    apply density _ _ _ (Real.exp (T/2)) _ h
    intro z hz; gcongr
    exact (neg_le_abs _).trans hz
  · apply density _ _ _ (Real.exp (T/2))
    intro z hz; gcongr
    exact (le_abs_self _).trans hz

end OAI.NumberTheory.Langlands.TimeGroup
