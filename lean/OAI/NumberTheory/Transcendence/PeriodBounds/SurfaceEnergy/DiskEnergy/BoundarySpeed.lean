module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.BoundaryExpansion
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.UniformCollars

/-!
# Velocities at the rim

*Arithmetic estimates* Lemma C.8 consequence. Extract uniform inward velocities
from the collar estimates, and interpret force and speed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open OAI.Analysis.Harmonic
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace T] [ChartedSpace ℂ T]

open Tangent
universe u
variable {ι : Type} {P : ι → Port S}
  {X : Type u} [MetricSpace X] [Space X] {f : S → X} {p : Port S} {x : X}

def streak (f : S → X) (p : Port S) (z : Circle) (t : ℝ) := f (p.read t z)

def watch (f : S → X) (p : Port S) (x y : X) (z : Circle) (s : ℝ) :=
  let b := chord x y (step s)
  let q := f (p.read s z)
  (dist x q ^ 2 + dist x b ^ 2 - dist b q ^ 2) / (2 * s ^ 2)

theorem Tonic.normalPairing_limit {z : Circle} {h M : ℝ} (H : Tonic x (streak f p z) h M)
    (y : X) :
    Tendsto (watch f p x y z) (𝓝[>] 0) (𝓝 (pair (log x y) (normal f p x z))) := by
  refine (H.feels y (r := id) (Ioc_mem_nhdsGT one_pos)).congr (fun s => ?_)
  rw [watch, cross, streak, id, dist_self, dist_comm (radial ..) x]
  change (dist x (f (p.read s z)) ^ 2 + dist x (chord x y (step s)) ^ 2 - 0 ^ 2 -
    dist (chord x y (step s)) (f (p.read s z)) ^ 2) / 2 / (s*s) = _
  rw [div_div, zero_pow (by decide), sub_zero, ← sq]

theorem Landfall.force_continuous (L : Landfall f p x) (y : X) :
    Continuous (force f p x y) := by
  simp_rw [funext (L.force_eq y)]
  exact continuous_pair continuous_const L.continuous

theorem Landfall.speed_continuous (L : Landfall f p x) :
    Continuous (speed f p x) := by
  rw [funext L.speed_eq]
  exact continuous_size.comp L.continuous

theorem Landfall.speed_limit (L : Landfall f p x) (z : Circle) :
    Tendsto (fun s => dist x (f (p.read s z)) / s)
      (𝓝[>] (0 : ℝ)) (𝓝 (speed f p x z)) := by
  rw [L.speed_eq z]
  refine ((continuous_size.tendsto _).comp (L.inward.tendsto_at z)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  rw [Function.comp_apply, size_scale _ (by positivity), size_log, inv_mul_eq_div]

theorem Landfall.flux_log (L : Landfall f p x) (y : X) :
    flux f p x y = 2 * Real.pi * ∫ z, pair (log x y) (normal f p x z) ∂OAI.Analysis.Harmonic.circleMeasure := by
  simp_rw [flux, L.force_eq]

variable [WSpace X] [CompleteSpace X] [DiskSpace X] {a : ι → X} {h C : ℝ}

theorem Calm.tonic (H : Calm.{u} P h C) (hh : 0 < h) (hf : Filled P a f)
    {D : ℝ} (ha : ∀ i j, dist (a i) (a j) ≤ D) (i : ι) (z : Circle) :
    Tonic (a i) (streak f (P i) z) h (C * D) where
  pos := hh
  split := fun {_ _} hs l ht =>
    (H.ordinary hf ha i ⟨hs.le, l.le.trans ht⟩ z).2.2 _ ⟨l,ht⟩

theorem Calm.normal_error (H : Calm.{u} P h C) (hh : 0 < h) (hf : Filled P a f)
    {D : ℝ} (ha : ∀ i j, dist (a i) (a j) ≤ D) (i : ι) {t : ℝ} (ht : t ∈ Ioc 0 h) (z : Circle) :
    dist (normal f (P i) (a i) z) (scale t⁻¹ (log (a i) (f ((P i).read t z)))) ≤ C * D * t :=
  (H.tonic hh hf ha i z).error ht

theorem Calm.normal_lip (H : Calm.{u} P h C) (hh : 0 < h) (hf : Filled P a f)
    {D : ℝ} (ha : ∀ i j, dist (a i) (a j) ≤ D) (i : ι) (z y : Circle) :
    dist (normal f (P i) (a i) z) (normal f (P i) (a i) y) ≤ C * D * dist z y := by
  refine le_of_tendsto (((H.tonic hh hf ha i z).ticks).dist ((H.tonic hh hf ha i y).ticks)) ?_
  filter_upwards [Ioc_mem_nhdsGT hh] with s hs
  rw [tick, tick, dist_scale _ _ (inv_nonneg.mpr hs.1.le), inv_mul_le_iff₀ hs.1]
  exact (dist_log_le ..).trans
    (((H.ordinary hf ha i ⟨hs.1.le,hs.2⟩ z).2.1 y).trans_eq (by ring))

variable [IsSurface S] [CompactSpace S] [Finite ι] [MeromorphicJets.ImmersionExistence]

theorem Filled.land (hf : Filled P a f) (hp : Legal P) (i : ι) :
    Landfall f (P i) (a i) := by
  obtain ⟨h, C, H⟩ := hp.harbor.{u}
  obtain ⟨D,hd,ha⟩ := diameter_bound a
  let T := H.calm.tonic H.wide hf ha i
  refine ⟨?_, ?_, fun y z => ((T z).normalPairing_limit y).limUnder_eq,
    fun z => (T z).speed.limUnder_eq⟩
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have ht : Tendsto (fun t : ℝ => C * D * t) (𝓝[>] 0) (𝓝 0) := by
      have k : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using k.const_mul (C*D)
    filter_upwards [ht.eventually (gt_mem_nhds hε), Ioc_mem_nhdsGT H.wide] with t ht ts z
    exact ((T z).error ts).trans_lt ht
  · exact (LipschitzWith.of_dist_le_mul (K := ⟨C*D, mul_nonneg H.pos.le hd⟩)
      (H.calm.normal_lip H.wide hf ha i)).continuous

theorem Filled.tonic (hf : Filled P a f) (hp : Legal P) (i : ι) :
    ∃ h M, ∀ z, Tonic (a i) (streak f (P i) z) h M := by
  obtain ⟨_,_,H⟩ := hp.harbor.{u}
  obtain ⟨_,_,ha⟩ := diameter_bound a
  exact ⟨_,_,H.calm.tonic H.wide hf ha i⟩

theorem Filled.force_limit (hf : Filled P a f) (hp : Legal P) (i : ι) (y : X) (z : Circle) :
    Tendsto (watch f (P i) (a i) y z) (𝓝[>] 0) (𝓝 (force f (P i) (a i) y z)) := by
  obtain ⟨_,_,t⟩ := hf.tonic hp i
  rw [(hf.land hp i).force_eq]
  exact (t z).normalPairing_limit y

theorem Filled.feels (hf : Filled P a f) (hp : Legal P) (i : ι) (y : X) (z : Circle)
    {r : ℝ → ℝ} (hr : ∀ᶠ s in 𝓝[>] 0, r s ∈ Ioc 0 1) :
    Tendsto (fun s =>
      cross (a i) (chord (a i) y (step (r s))) (a i) (f ((P i).read s z)) / (r s*s))
      (𝓝[>] 0) (𝓝 (force f (P i) (a i) y z)) := by
  obtain ⟨_,_,t⟩ := hf.tonic hp i
  rw [(hf.land hp i).force_eq]
  exact (t z).feels y hr

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
