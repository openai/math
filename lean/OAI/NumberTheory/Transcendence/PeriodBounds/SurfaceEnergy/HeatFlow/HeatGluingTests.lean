module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatIncrementBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus.WeakCalculus

/-!
# Gluing compact tests
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT MeasureTheory Set Filter Metric
open scoped ENNReal unitInterval Topology

open scoped Laplacian

lemma read_all {K : Set ℂ} {φ : ℂ → ℝ} (d : ℂ → ℝ) (h : ∀ z ∉ K, φ z = 0) :
    reading K d φ = ∫ z, d z * φ z :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by rw [h z hz, mul_zero]

lemma read_test {K L : Set ℂ} (hk : IsCompact K) (hl : IsCompact L)
    {r} (hr : Torch K r) (hr' : Torch L r) (d w : ℂ → ℝ) :
    reading K d (r * w) = reading L d (r * w) ∧
    reading K d (Δ r) = reading L d (Δ r) :=
  ⟨(read_all d (fun _ hz => by simp [hr.out hz])).trans
    (read_all d (fun _ hz => by simp [hr'.out hz])).symm,
    (read_all d (fun _ => hr.lap_out hk)).trans (read_all d (fun _ => hr'.lap_out hl)).symm⟩

lemma read_zero (K : Set ℂ) (d : ℂ → ℝ) : reading K d 0 = 0 := by simp [reading]

lemma read_add {K : Set ℂ} (hk : IsCompact K) {d φ ψ : ℂ → ℝ} (hd : IntegrableOn d K)
    (hc : ContinuousOn φ K) (hc' : ContinuousOn ψ K) :
    reading K d (φ+ψ) = reading K d φ + reading K d ψ :=
  Reads.congr hk.measurableSet (reads hk hd (hc.add hc'))
    ((reads hk hd hc).add (reads hk hd hc')) fun _ _ => mul_add ..

lemma WeakStepBounds.glue {K : Set ℂ} (hk : IsCompact K) {w D} (hw : ContinuousOn w K)
    (h : ∀ z ∈ K, ∃ L ∈ 𝓝 z, IsCompact L ∧ WeakStepBounds L w D) :
    WeakStepBounds K w D := by
  have hp (t) (ht : 0 ≤ t) : Clears K (𝓝[Ici 0] t) D (D t) := by
    refine Clears.glue hk (fun z hz => ?_)
    obtain ⟨L,m,_,k⟩ := h z hz
    exact ⟨L,m,k.path t ht⟩
  refine ⟨hp,fun r hr t ht => ?_⟩
  refine WeakCalculus.planePatches (Torch K) (fun r =>
    Flame (fun s => reading K (D s) (r * w)) t (reading K (D t) (Δ r))) hr
    (hk.of_isClosed_subset (isClosed_tsupport _) (hr.supp hk)) ?_ ?_ ?_ ?_
  · intro _
    have e : Δ (0 : ℂ → ℝ) = 0 := InnerProductSpace.laplacian_const
    simp only [zero_mul, e, read_zero]
    exact Flame.constant _ _
  · intro a b ha hb hfa hfb
    apply Flame.sum hfa hfb
    · intro s hs
      rw [add_mul]
      exact read_add hk (hp s (ht.trans hs)).base
        (ha.cont.continuousOn.mul hw) (hb.cont.continuousOn.mul hw)
    · rw [show Δ (a+b) = Δ a + Δ b from
        funext fun _ => ha.diff.contDiffAt.laplacian_add hb.diff.contDiffAt]
      exact read_add hk (hp t ht).base ha.lap_cont.continuousOn hb.lap_cont.continuousOn
  · intro a b ha hc hn
    exact ⟨ha.diff.mul (hc.of_le (by decide)),
      fun _ hz => by simp [ha.out hz], fun z => mul_nonneg (ha.nonneg z) (hn z).1⟩
  · intro z hz
    obtain ⟨L,m,hl,k⟩ := h z (hr.supp hk hz)
    refine ⟨L,m,fun a ha hs => ?_⟩
    have ha' : Torch L a := { ha with
      out := fun _ hz => image_eq_zero_of_notMem_tsupport (fun hx => hz (hs hx)) }
    simp_rw [fun d => (read_test hk hl ha ha' d w).1, (read_test hk hl ha ha' _ w).2]
    exact k.test a ha' t ht

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
