module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.SlotsSamples
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Weighted batches

Probe sampling weights are eventually valid batches.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

structure Batch (ι : Type*) where
  active : Finset ι
  weight : ι → ℝ

namespace Batch

variable {ι X Y : Type*} (b : Batch ι) [MeasurableSpace X] [MeasurableSpace Y]

def mass := ∑ i ∈ b.active, b.weight i

def wt (i) := b.weight i / b.mass

def avg (f : ι → ℝ) := ∑ i ∈ b.active, b.wt i * f i

def mix (μ : ι → Measure X) := ∑ i ∈ b.active, ENNReal.ofReal (b.wt i) • μ i

structure Valid : Prop where
  pos : 0 < b.mass
  nonneg (i) : i ∈ b.active → 0 ≤ b.weight i

theorem avg_congr {f g} (h : ∀ i ∈ b.active, f i = g i) : b.avg f = b.avg g :=
  Finset.sum_congr rfl fun i hi => congrArg _ (h i hi)

theorem avg_add (f g) : b.avg (fun i => f i + g i) = b.avg f + b.avg g := by
  simp only [avg, mul_add, Finset.sum_add_distrib]

theorem avg_mul (f) (c) : b.avg (fun i => f i * c) = b.avg f * c := by
  simp only [avg, ← mul_assoc, ← Finset.sum_mul]

theorem mix_apply (μ : ι → Measure X) (s) :
    b.mix μ s = ∑ i ∈ b.active, ENNReal.ofReal (b.wt i) * μ i s := by
  simp only [mix, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]

theorem mix_congr {μ ν : ι → Measure X} (h : ∀ i ∈ b.active, μ i = ν i) :
    b.mix μ = b.mix ν :=
  Finset.sum_congr rfl fun i hi => congrArg _ (h i hi)

theorem map_mix (μ : ι → Measure X) {f : X → Y} (hf : Measurable f) :
    (b.mix μ).map f = b.mix fun i => (μ i).map f := by
  ext s hs
  simp only [Measure.map_apply hf hs, mix_apply]

theorem ae_mix {μ : ι → Measure X} {P : X → Prop}
    (h : ∀ i ∈ b.active, ∀ᵐ x ∂μ i, P x) : ∀ᵐ x ∂b.mix μ, P x := by
  rw [ae_iff, mix_apply]
  exact Finset.sum_eq_zero fun i hi => mul_eq_zero_of_right _ (h i hi)

namespace Valid

variable {b} (v : b.Valid)
include v

theorem wt_nonneg (i) (hi : i ∈ b.active) : 0 ≤ b.wt i :=
  div_nonneg (v.nonneg i hi) v.pos.le

theorem wt_sum : ∑ i ∈ b.active, b.wt i = 1 := by
  unfold wt
  rw [← Finset.sum_div]
  exact div_self v.pos.ne'

theorem avg_const (c) : b.avg (fun _ => c) = c := by
  rw [avg, ← Finset.sum_mul, v.wt_sum, one_mul]

theorem avg_mono {f g} (h : ∀ i ∈ b.active, f i ≤ g i) : b.avg f ≤ b.avg g :=
  Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (v.wt_nonneg i hi)

theorem mass_avg (f) : b.mass * b.avg f = ∑ i ∈ b.active, b.weight i * f i := by
  rw [avg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [← mul_assoc, wt, mul_div_cancel₀ _ v.pos.ne']

theorem mix_const (μ : Measure X) : b.mix (fun _ => μ) = μ := by
  rw [mix, ← Finset.sum_smul, ← ENNReal.ofReal_sum_of_nonneg v.wt_nonneg,
    v.wt_sum, ENNReal.ofReal_one, one_smul]

theorem mix_prob {μ : ι → Measure X} (h : ∀ i ∈ b.active, IsProbabilityMeasure (μ i)) :
    IsProbabilityMeasure (b.mix μ) := by
  constructor
  rw [mix_apply]
  have e : ∑ i ∈ b.active, ENNReal.ofReal (b.wt i) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg v.wt_nonneg, v.wt_sum, ENNReal.ofReal_one]
  refine Eq.trans (Finset.sum_congr rfl fun i hi => ?_) e
  rw [(h i hi).measure_univ, mul_one]

theorem mix_real {μ : ι → Measure X} (h : ∀ i ∈ b.active, IsFiniteMeasure (μ i)) (s) :
    (b.mix μ).real s = b.avg fun i => (μ i).real s := by
  rw [Measure.real, mix_apply, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (v.wt_nonneg i hi)]
    rfl
  · intro i hi
    have := h i hi
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

theorem integral_mix {μ : ι → Measure X} {f : X → ℝ}
    (h : ∀ i ∈ b.active, Integrable f (μ i)) :
    ∫ x, f x ∂b.mix μ = b.avg fun i => ∫ x, f x ∂μ i := by
  rw [mix, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (v.wt_nonneg i hi)]
  · exact fun i hi => (h i hi).smul_measure ENNReal.ofReal_ne_top

end Valid
end Batch

open ArithmeticIntersections

namespace Probe

variable {L : ℝ} {q : Probe L} {U : Set Nat.Primes}

def batch (q : Probe L) (U : Set Nat.Primes) (B : Box L) (i : Index) : Batch Nat.Primes :=
  ⟨q.samples U B i, q.sampleWeight B i⟩

theorem Valid.mass_batch (v : q.Valid) (hU : Horizon U) (B : Box L) :
    Tendsto (fun i => (q.batch U B i).mass) q.flt (𝓝 B.mass) :=
  v.sample_mass hU B

theorem Valid.batch (v : q.Valid) (hU : Horizon U) (B : Box L) :
    ∀ᶠ i in q.flt, (q.batch U B i).Valid := by
  filter_upwards [(v.mass_batch hU B).eventually (lt_mem_nhds B.mass_pos),
    v.lens U B] with i hm hi
  exact ⟨hm, fun p hp => (div_pos (hi p hp).pos (scale_pos i)).le⟩

end Probe
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
