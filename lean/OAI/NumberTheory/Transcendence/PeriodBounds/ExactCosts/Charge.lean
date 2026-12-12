module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts.ChargeSupport
import Mathlib.Probability.Kernel.Composition.Lemmas

/-!
## Changing charge

Rescale spatial coordinates and prices. Homogeneous gap and exact prices.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts

open Tensor Tensor.Flat Filter Topology
open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open MeasureTheory ProbabilityTheory Arith EmbeddingLaw TopologicalSpace VolumeComparison
attribute [local instance] Arith.primes_fact

variable {t u : ℝ} {v : RPlace}

lemma map_invariant_scale (μ : Measure (Warm v t))
    (h : ∀ z, μ.map (fun P => P.translate z) = μ)
    (ht : 0 < t) (hu : 0 < u) (z) :
    (μ.map (fun P => P.scale ht hu)).map (fun P => P.translate z) =
      μ.map (fun P => P.scale ht hu) := by
  conv => rhs; rw [← h ((u/t)⁻¹ • z)]
  rw [Measure.map_map (Warm.continuous_translate _).measurable
      (Warm.continuous_scale ht hu).measurable, Measure.map_map
      (Warm.continuous_scale ht hu).measurable (Warm.continuous_translate _).measurable]
  simp [Function.comp_def, Warm.translate_scale]

lemma map_mirror_scale (μ : Measure (Warm none t)) (ht : 0 < t) (hu : 0 < u) :
    (μ.map (fun P => P.scale ht hu)).map Thermal.conjugate =
      (μ.map Thermal.conjugate).map (fun P => Warm.scale (v := none) P ht hu) := by
  rw [Measure.map_map Thermal.continuous_conjugate.measurable
      (Warm.continuous_scale (v := none) ht hu).measurable, Measure.map_map
      (Warm.continuous_scale (v := none) ht hu).measurable Thermal.continuous_conjugate.measurable]
  congr 1

variable {X K : Type} [Field K] {B : ConicProfile K}

lemma ConicProfile.ρ_scale [Finite X] [Nonempty X] (B : ConicProfile K) (ht : 0 < t) (hu : 0 < u)
    (L : Layout Plane X) (x) :
    B.ρ (L.map ((u/t)⁻¹ • ·)) x ^ (u/t) = B.ρ L x := by
  rw [B.ρ_smul _ (by positivity), ← Real.rpow_mul (B.nn ..),
    inv_mul_cancel₀ (by positivity), Real.rpow_one]

lemma ConicProfile.scale_cost [Finite X] [Nonempty X] (B : ConicProfile K)
    (ht : 0 < t) (hu : 0 < u) (L : Layout Plane X) (x) {r : ℝ} (hr : 0 ≤ r) :
    (B.ρ (L.map ((u/t)⁻¹ • ·)) x * r ^ t) ^ (u/t) = B.ρ L x * r ^ u := by
  rw [Real.mul_rpow (B.nn ..) (by positivity), B.ρ_scale ht hu, ← Real.rpow_mul hr,
    mul_div_cancel₀ _ ht.ne']

lemma PriceBounds.scale {σ} {P : Warm v t} (h : PriceBounds B v σ P)
    (ht : 0 < t) (hu : 0 < u) :
    PriceBounds B v σ (P.scale ht hu) where
  upper L x := by
    rw [Warm.scale_ρ, ← B.scale_cost ht hu _ _ (size_nonneg ..)]
    exact Real.rpow_le_rpow (P.nn ..) (h.upper ..) (by positivity)
  kernel LX LY M y := by
    have hc := opNorm_nonneg v (M.map σ)
    rw [Warm.scale_ρ, Warm.scale_ρ, ← B.scale_cost ht hu _ _ hc,
      ← Real.mul_rpow (mul_nonneg (B.nn ..) (by positivity)) (P.nn ..), Layout.map_prod]
    exact Real.rpow_le_rpow (P.nn ..) (h.kernel ..) (by positivity)

lemma Kind.scale {σ μ} (h : Kind B v t σ μ)
    (ht : 0 < t) (hu : 0 < u) :
    Kind B v u σ (μ.map (fun P => P.scale ht hu)) where
  invariant := map_invariant_scale μ h.invariant ht hu
  perks := by
    rw [support_map _ (Warm.continuous_scale ht hu)]
    rintro _ ⟨P,hP,rfl⟩
    exact (h.perks P hP).scale ht hu

namespace Sheet

variable {s : Set RPlace} (D : Sheet B s t)

def scale (ht : 0 < t) (hu : 0 < u) : Sheet B s u where
  arch := D.arch
  law v hv := (D.law v hv).map fun P => P.scale ht hu
  markov _ _ := Kernel.IsMarkovKernel.map _ (Warm.continuous_scale ht hu).measurable
  kind v hv σ := by
    rw [Kernel.map_apply _ (Warm.continuous_scale ht hu).measurable]
    exact (D.kind v hv σ).scale ht hu
  mirror σ := by
    rw [Kernel.map_apply _ (Warm.continuous_scale ht hu).measurable,
      Kernel.map_apply _ (Warm.continuous_scale ht hu).measurable,
      map_mirror_scale, D.mirror]

lemma law_scale (ht : 0 < t) (hu : 0 < u) (v : RPlace) (hv : v ∈ s) (σ) :
    (D.scale ht hu).law v hv σ = (D.law v hv σ).map (fun P => P.scale ht hu) :=
  Kernel.map_apply _ (Warm.continuous_scale ht hu).measurable σ

variable [CharZero K] [Algebra.IsAlgebraic ℚ K]

lemma scale_joint (ht : 0 < t) (hu : 0 < u) (v : RPlace) (hv : v ∈ s) :
    MeasurePreserving (fun z => (z.1, z.2.scale ht hu))
      (D.joint v hv) ((D.scale ht hu).joint v hv) :=
  ⟨measurable_fst.prodMk ((Warm.continuous_scale ht hu).measurable.comp measurable_snd),
   (Measure.compProd_map (Warm.continuous_scale ht hu).measurable).symm⟩

lemma mean_scale (ht : 0 < t) (hu : 0 < u) (v : RPlace) (hv : v ∈ s)
    [Finite X] [Nonempty X] (L : Layout Plane X) (x : X → K) :
    (D.scale ht hu).mean v hv L x = u/t * D.mean v hv (L.map ((u/t)⁻¹ • ·)) x := by
  have h := D.scale_joint ht hu v hv
  unfold mean
  rw [← h.map_eq, integral_map h.measurable.aemeasurable
    (measurable_draw x (fun y => (Warm.continuous_log L y).measurable)
      measurable_fst measurable_snd).aestronglyMeasurable]
  simp [Warm.scale_log, integral_const_mul]

lemma Bridge.scale {D : Sheet B s t} (h : D.Bridge)
    (ht : 0 < t) (hu : 0 < u) : (D.scale ht hu).Bridge := by
  intro X _ _ L N x hx g d hg hd hs S hS ha b hb htail
  have hp : 0 < (u/t)⁻¹ := by positivity
  refine le_trans ?_ (le_trans
    (mul_le_mul_of_nonneg_left
      (h _ _ x hx _ d (mul_pos hp hg) hd (hs.smul hp.le) S hS ha b hb htail)
      (show 0 ≤ u/t from by positivity)) ?_)
  · apply le_of_eq
    simp only [ConicProfile.margin, ConicProfile.log_smul _ _ hp.le]
    field_simp
  · apply le_of_eq
    rw [mul_add, ← mul_assoc (u/t) t, div_mul_cancel₀ _ ht.ne', Finset.mul_sum]
    simp only [mean_scale, ConicProfile.log_smul _ _ hp.le, mul_sub,
      mul_inv_cancel_left₀ (div_ne_zero hu.ne' ht.ne')]

end Sheet

/-- Re-read charges by any positive schedule; rescale the sampled prices. -/
def Roof.reheat [CharZero K] [Algebra.IsAlgebraic ℚ K] {s : Set RPlace} (D : Roof K s)
    (raw : ℝ → ℝ) (h : ∀ u, 0 < u → 0 < raw u) :
    Roof K s where
  bench := D.bench
  sheet _ hu := (D.sheet _ (h _ hu)).scale (h _ hu) hu
  bridge _ hu := Sheet.Bridge.scale (D.bridge _ (h _ hu)) (h _ hu) hu

end OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts
