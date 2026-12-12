module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatIncrementBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.ScaledPrimitives
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.PointwiseEnergy

/-!
# Stationarity and isometric transport
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT MeasureTheory Set Filter Metric
open scoped ENNReal unitInterval Topology

universe u

variable
  {X : Type u} [MetricSpace X] [WSpace X] [Space X]
  [CompleteSpace X] [DiskSpace X] [PureSpace X]
  {U K : Set ℂ} {w : ℂ → ℝ}

lemma coats_stationary [FieldRecovery.PairedData.{u}] {τ} (ht : 0 < τ)
    (hm : Mat U K) (hw : ∀ z ∈ K, 0 < w z)
    {f : ℂ → X} (hf : WHolo f U) (hl : LocallyLipschitzOn U f)
    {B : Form X} (hb : B.Valid) :
    LocalEulerLimit U K w τ f f := by
  have : Nonempty X := ⟨f 0⟩
  have fog := fog hm.cp (hl.continuousOn.mono hm.sub)
  refine ⟨fog,B,fun _ => f,fun _ => 0,hb,fog.self _, tendsto_const_nhds,
    fun _ => ⟨hl,fun g hg he => ?_⟩⟩
  have nn : 0 ≤ FieldRecovery.diff B K f g :=
    (integral_nonneg (fun _ => dirichlet_nonneg ..)).trans
      ((FieldRecovery.PairedData.chart hm.op hm.cp hm.sub).minimal hb hl hg hf he)
  rw [show reading K (apart f f) w = 0 by simp [reading,apart], add_zero]
  exact add_nonneg (setIntegral_nonneg hm.cp.measurableSet
    (fun z hz => mul_nonneg (sq_nonneg _) (hw z hz).le)) (by positivity)

lemma eulerApproximation_stationary [FieldRecovery.PairedData.{u}] {f : ℂ → X}
    (hm : Mat U K) (hw : ∀ z ∈ K, 0 < w z) (hf : WHolo f U) (hl : LocallyLipschitzOn U f)
    {B : Form X} (hb : B.Valid) :
    Kindle U K w (fun _ => f) := by
  have : Nonempty X := ⟨f 0⟩
  have fog := fog hm.cp (hl.continuousOn.mono hm.sub)
  exact ⟨fun _ => f, fun _ => rfl, fun _ _ => fog.self _, fun τ ht _ _ =>
    coats_stationary ht hm hw hf hl hb⟩

variable
  {Y : Type u} [MetricSpace Y] [WSpace Y] [Space Y]
  [CompleteSpace Y] [DiskSpace Y] [PureSpace Y]
  [MeshCosts.DilationBounds.{u,u}]

lemma LocalEulerLimit.post {τ} {a f : ℂ → X} (h : LocalEulerLimit U K w τ a f)
    (b : X ≃ᵢ Y) (hb : WMap b) :
    LocalEulerLimit U K w τ (b ∘ a) (b ∘ f) := by
  have : Nonempty X := ⟨f 0⟩
  have : Nonempty Y := ⟨b (f 0)⟩
  have hw : WMap b.symm := by
    refine ⟨b.symm.continuous, fun u v huv => b.injective ?_⟩
    rw [b.apply_symm_apply, hb.map v u (fun z => by rw [← huv, b.apply_symm_apply])]
  obtain ⟨ha,B,F,e,hB,hF,he,opt⟩ := h
  let D := MeshCosts.drawn B b.symm 1
  have hv : D.Valid := (MeshCosts.DilationBounds.melt hw one_pos (by simp [b.symm.dist_eq]) hB).valid
  have cost (g : ℂ → Y) : D.cost g = B.cost (b.symm ∘ g) := by
    ext z
    simp [D, Form.cost, MeshCosts.drawn, dirichlet_isometry_comp b.symm.isometry]
  refine ⟨ha.post b,D,_,e,hv,hF.post b,he,fun n => ⟨?_, fun g hg he => ?_⟩⟩
  · rw [locallyLipschitzOn_iff_restrict]
    exact b.isometry.lipschitzWith.locallyLipschitz.comp (opt n).lip.restrict
  · have hh : LocallyLipschitzOn U (b.symm ∘ g) := by
      rw [locallyLipschitzOn_iff_restrict]
      exact b.symm.isometry.lipschitzWith.locallyLipschitz.comp hg.restrict
    have he : EqOn (b.symm ∘ g) (F n) (U \ K) := fun z hz => by simp [he hz]
    have ga : apart (b ∘ a) g = apart a (b.symm ∘ g) := by
      rw [← apart_comp b a]
      simp [Function.comp_def]
    rw [apart_comp, ga, FieldRecovery.diff, cost g, cost, show b.symm ∘ b ∘ F n = F n by
      simp [Function.comp_def]]
    exact (opt n).opt _ hh he

lemma Kindle.post {F : ℝ → ℂ → X} (h : Kindle U K w F)
    (b : X ≃ᵢ Y) (hb : WMap b) :
    Kindle U K w (fun t => b ∘ F t) := by
  obtain ⟨f,h,hf,hc⟩ := h
  exact ⟨fun p => b ∘ f p, fun t => by simp [h],
    fun _ ht => (hf _ ht).post b, fun _ ht _ hs => (hc _ ht _ hs).post b hb⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
