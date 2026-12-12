module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatCompactCharts
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatCompactComparison
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatLiminfGluing

/-!
# Local semicontinuity
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT MeasureTheory Set Filter Metric
open scoped ENNReal unitInterval Topology

universe u

variable
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [MeasurableSpace S]
  [IsSurface S] [BorelSpace S]
  {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
  {p : T → S} {g : ConformalMetric S}
  {X : Type u} [MetricSpace X] {ρ : deck p →* (X ≃ᵢ X)} {s : Set S}
  {h : T → X} {f : ℕ → T → X}

lemma square_gap_on (hp : Reg p) (hq : Hol p) (g : ConformalMetric S) (hs : IsOpen s)
    {f} (hf : FieldOn ρ s f) (hh : FieldOn ρ s h)
    {K} (hk : K ⊆ s) (hc : IsCompact K) :
    IntegrableOn (fun x => gap p f h x ^ 2) K g.area :=
  (((gap_cont_local hp hq hs hf hh).pow 2).mono hk).integrableOn_compact hc

lemma gap_limit (hp : Reg p) (hq : Hol p) (hs : IsOpen s)
    (hf : ∀ n, FieldOn ρ s (f n)) (hh : FieldOn ρ s h)
    (hl : ∀ K : Set S, K ⊆ s → IsCompact K →
      Tendsto (fun n => ∫ x in K, gap p (f n) h x ^ 2 ∂g.area) atTop (𝓝 0))
    (i : Page p) {K} (hk : K ⊆ i.t.source) (hc : IsCompact K) (hm : MapsTo i.t K s) :
    Tendsto (fun n => ∫ z in K, dist (f n (i.c z)) (h (i.c z)) ^ 2) atTop (𝓝 0) := by
  obtain ⟨C, -, hC⟩ := unweigh i.t g hk hc
  have hi := hc.image_of_continuousOn (i.t.continuousOn.mono hk)
  have hv := (hl _ hm.image_subset hi).const_mul C
  rw [mul_zero] at hv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv
    (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_)
  refine le_trans ?_ (hC _ (square_gap_on hp hq g hs (hf n) hh hm.image_subset hi)
    (fun _ => sq_nonneg _)).2
  apply le_of_eq
  refine setIntegral_congr_fun hc.measurableSet (fun z hz => ?_)
  rw [i.gap hp (hf n) hh (hm hz)]

lemma pay_lower
    [WSpace X] [Space X] [CompleteSpace X] [DiskSpace X] [PureSpace X]
    [Rope.{u}] [FieldRecovery.PairedData.{u}] [FieldRecovery.Echo.{u}] [FieldRecovery.ExistenceOfSamples.{u}] [MeshCosts.Wash.{u}]
    (alg : MetricVelocity.Foundations.{0,0}) {B : Form X} (hb : B.Valid) (hease : LocalCostLaws B)
    (hp : Reg p) (hq : Hol p) (hs : IsOpen s)
    (hf : ∀ n, FieldOn ρ s (f n)) (hh : FieldOn ρ s h)
    (hl : ∀ K : Set S, K ⊆ s → IsCompact K →
      Tendsto (fun n => ∫ x in K, gap p (f n) h x ^ 2 ∂g.area) atTop (𝓝 0))
    {μ : ℕ → Measure S} {ν}
    (hm : ∀ n, CostOn B p s (f n) (μ n)) (hn : CostOn B p s h ν) :
    ν s ≤ liminf (fun n => μ n s) atTop := by
  have : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace (H := ℂ) (M := S)
  refine Pack.glue hs (fun x hx => ?_)
  obtain ⟨i, hi⟩ := Page.cover hp hq x
  refine ⟨_, hs.inter i.t.open_target, ⟨hx, hi⟩, fun w hw hw' => ?_⟩
  let U := i.t.source ∩ i.t ⁻¹' w
  have op : IsOpen U := i.t.continuousOn.isOpen_inter_preimage i.t.open_source hw
  have mapsTo : MapsTo i.t U s := fun _ hz => (hw' hz.2).1
  let u := h ∘ i.c
  have hu : LocallyLipschitzOn U u := hh.page i inter_subset_left mapsTo
  have : Nonempty X := ⟨u 0⟩
  refine Pack.compact ν hw (fun L hlw hLc => ?_)
  let K := i.t.symm '' L
  have hlt := hlw.trans (hw'.trans inter_subset_right)
  have hk : IsCompact K := hLc.image_of_continuousOn (i.t.symm.continuousOn.mono hlt)
  have hku : K ⊆ U := image_subset_iff.mpr fun z hz =>
    ⟨i.t.map_target (hlt hz), by simpa [i.t.right_inv (hlt hz)] using hlw hz⟩
  obtain ⟨J, hj, hkj, hju⟩ := exists_compact_between hk op hku
  have hJ : Mat U J := ⟨op, hj, hju⟩
  have hK : Mat U K := ⟨op, hk, hku⟩
  have ik : i.t '' K = L := by
    unfold K
    rw [image_image]
    exact (image_congr (g := id) (fun z hz => i.t.right_inv (hlt hz))).trans (image_id _)
  rw [← ik, hn.page i (hku.trans inter_subset_left) hk.measurableSet (mapsTo.mono_left hku),
    ← integratedCost_ofReal hease hK hu]
  refine (le_liminf_iff).mpr (fun y hy => ?_)
  have yfin := (hy.trans ENNReal.ofReal_lt_top).ne
  rw [ENNReal.lt_ofReal_iff_toReal_lt yfin] at hy
  let ε := (pay B K u - y.toReal) / 2
  have he : 0 < ε := half_pos (sub_pos.mpr hy)
  obtain ⟨A, -, hcomp⟩ := Slice.compare alg hb hease hJ hk hkj hu he
  have he' : A * 0 < ε := by rwa [mul_zero]
  have js := hju.trans inter_subset_left
  have jm := mapsTo.mono_left hju
  filter_upwards [((gap_limit hp hq hs hf hh hl i js hj jm).const_mul A).eventually
    (gt_mem_nhds he')] with n hn
  have hv := (hf n).page i inter_subset_left mapsTo
  apply lt_of_lt_of_le _ (measure_mono (show i.t '' J ⊆ w from
    image_subset_iff.mpr (hju.trans inter_subset_right)))
  rw [(hm n).page i js hj.measurableSet jm, ← integratedCost_ofReal hease hJ hv,
    ENNReal.lt_ofReal_iff_toReal_lt yfin]
  change A * (∫ z in J, dist ((f n ∘ i.c) z) (u z) ^ 2) < ε at hn
  have hv' := hcomp _ hv
  unfold ε at hn hv'
  linarith only [hn, hv']

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
