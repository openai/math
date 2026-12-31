module

public import OAI.NumberTheory.Langlands.Jensen.ExpBound
import OAI.NumberTheory.Langlands.BLine.LineBasic

/-! # Sufficient conditions for tameness -/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.Jensen

open Geometry.Langlands

universe u
variable {C : Ac.{u}} [Tensor C] [Rows C] {S : LMS C} {A : Row C}
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

variable {c M N : ℝ}

lemma expBound_small (hc : 0 ≤ c) (hN : 1 < N) (M : ℝ) :
    ∃ δ > 0, ∀ ⦃C : Ac.{u}⦄ [Tensor C] [Rows C] ⦃S : LMS C⦄ ⦃A : Row C⦄ ⦃x y : S A⦄,
      ExpBound (displacement 0 x) (4 * c) M →
      ExpBound (displacement 0 y) (4 * c) M →
      rdist x y < δ →
      ExpBound (displacement x y) c N := by
  obtain ⟨r, hr, hm⟩ : ∃ r > 0, 1 + r * M < N := by
    have : ∀ᶠ r in 𝓝[>] (0 : ℝ), 1 + r * M < N :=
      (show ContinuousWithinAt (fun r ↦ 1 + r * M)
        (Ioi 0) 0 by fun_prop) (Iio_mem_nhds (by simpa using hN))
    exact (eventually_mem_nhdsWithin.and this).exists
  obtain ⟨δ, hd, hd'⟩ : ∃ δ > 0, 1 + r⁻¹ * c * δ + r * M < N := by
    have : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 1 + r⁻¹ * c * δ + r * M < N :=
      (show ContinuousWithinAt (fun δ ↦ 1 + r⁻¹ * c * δ + r * M)
        (Ioi 0) 0 by fun_prop) (Iio_mem_nhds (by simpa using hm))
    exact (eventually_mem_nhdsWithin.and this).exists
  refine ⟨δ, hd, ?_⟩
  intro D _ _ T B x y hx hy h
  rw [show 4 * c = 2 * (2 * c) by ring] at hx hy
  refine ((hx.symm.triangle (by positivity) hy).approx hc hr).mono ?_
  rw [T.mass]
  exact le_trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h.le
    (by positivity))) le_rfl) hd'.le

lemma ExpBound.of_bounded {x y : S A} (hc : 0 ≤ c)
    (h : y ∈ Icc (shift x (-M)) (shift x M)) :
    ExpBound (displacement x y) c (Real.exp (c * M)) := by
  have a : ∀ᵐ t ∂displacement x y, ‖Real.exp (c * |t|)‖ ≤ Real.exp (c * M) := by
    filter_upwards [(le_ae_displacement ..).mpr h.1, (ae_displacement_le ..).mpr h.2] with t ht ht'
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr <| mul_le_mul_of_nonneg_left (abs_le.mpr ⟨ht,ht'⟩) hc
  refine ⟨(integrable_const _).mono' (by fun_prop) a, (le_abs_self _).trans ?_⟩
  simpa using norm_integral_le_of_norm_le_const a

open BLine

variable {U : Set (BLine K)} {E : Type*} {S' : E → LMS C} {x : (e : E) → K → S' e A}

lemma UniformTameOn.of_rdist
    (hc : ∀ z, pt z ∈ U → ∀ δ > 0, ∀ᶠ y in 𝓝 z, ∀ e, rdist (x e z) (x e y) < δ)
    (ht : ∀ p ∈ U, ∀ c > 0, ∃ M, ∀ᶠ z in p.cn, ∀ e,
      ExpBound (displacement 0 (x e z)) c M) :
    UniformTameOn U x := by
  refine ⟨fun p hp ↦ ⟨1, zero_lt_one, ht p hp 1 zero_lt_one⟩, ?_⟩
  intro z hz c hc' N hN
  obtain ⟨M, h⟩ := ht _ hz (4*c) (by positivity)
  rw [cn_pt] at h
  obtain ⟨δ,d,hδ⟩ := expBound_small.{u} hc'.le hN M
  filter_upwards [h, hc z hz δ d] with y hy hy'
  exact fun e ↦ hδ (h.self_of_nhds e) (hy e) (hy' e)

lemma UniformTameOn.of_moments
    (hc : ∀ z, pt z ∈ U → ∀ δ > 0, ∀ᶠ y in 𝓝 z, ∀ e, dist (x e z) (x e y) < δ)
    (ht : ∀ p ∈ U, ∀ c > 0, ∃ M, ∀ᶠ z in p.cn, ∀ e,
      ExpBound (displacement 0 (x e z)) c M) :
    UniformTameOn U x := by
  refine .of_rdist ?_ ht
  intro z hz δ d
  filter_upwards [hc z hz δ d] with y hy
  intro e
  exact lt_of_le_of_lt (by simpa using BTMetric.rdist_le_dist (x e z) (x e y)) (hy e)

lemma UniformTameOn.of_bounded
    (hc : ∀ z, pt z ∈ U → ∀ δ > 0, ∀ᶠ y in 𝓝 z, ∀ e, dist (x e z) (x e y) < δ)
    (hb : ∀ p ∈ U, ∃ M, ∀ᶠ z in p.cn, ∀ e, x e z ∈ Icc (shift 0 (-M)) (shift 0 M)) :
    UniformTameOn U x := by
  refine .of_moments hc (fun p hp c hc ↦ ?_)
  obtain ⟨M,h⟩ := hb p hp
  exact ⟨_, h.mono fun _ hz e ↦ ExpBound.of_bounded hc.le (hz e)⟩

variable {f : K → S A}

lemma TameOn.of_rdist
    (hc : ∀ z, pt z ∈ U → ∀ δ > 0, ∀ᶠ y in 𝓝 z, rdist (f z) (f y) < δ)
    (ht : ∀ p ∈ U, ∀ c > 0, ∃ M, ∀ᶠ z in p.cn, ExpBound (displacement 0 (f z)) c M) :
    TameOn U f := by
  refine ⟨fun p hp ↦ ⟨1, zero_lt_one, ht p hp 1 zero_lt_one⟩, ?_⟩
  intro z hz c hc' N hN
  obtain ⟨M, h⟩ := ht _ hz (4*c) (by positivity)
  rw [cn_pt] at h
  obtain ⟨δ,d,hδ⟩ := expBound_small.{u} hc'.le hN M
  filter_upwards [h, hc z hz δ d] with y hy hy'
  exact hδ h.self_of_nhds hy hy'

lemma TameOn.of_moments (hc : ∀ z, pt z ∈ U → ContinuousAt f z)
    (ht : ∀ p ∈ U, ∀ c > 0, ∃ M, ∀ᶠ z in p.cn, ExpBound (displacement 0 (f z)) c M) :
    TameOn U f := by
  refine .of_rdist ?_ ht
  intro z hz δ d
  filter_upwards [Metric.tendsto_nhds.mp (hc z hz) δ d] with y hy
  rw [dist_comm] at hy
  exact lt_of_le_of_lt (by simpa using BTMetric.rdist_le_dist (f z) (f y)) hy

lemma TameOn.of_bounded (hc : ∀ z, pt z ∈ U → ContinuousAt f z)
    (hb : ∀ p ∈ U, ∃ M, ∀ᶠ z in p.cn, f z ∈ Icc (shift 0 (-M)) (shift 0 M)) :
    TameOn U f := by
  refine .of_moments hc (fun p hp c hc ↦ ?_)
  obtain ⟨M,h⟩ := hb p hp
  exact ⟨_, h.mono fun _ hz ↦ ExpBound.of_bounded hc.le hz⟩

end OAI.NumberTheory.Langlands.Jensen
