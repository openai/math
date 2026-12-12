module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatPlaneEnergy
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.SurfaceCosts
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.SurfaceMeasures
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.EnergyLaws
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CompactBounds
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.SurfaceCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Local comparison on compacta

For the clipping step common with lower semicontinuity
of the compact-surface cost, we now rely directly on
Revet, after passing to the compact-surface model as usual.
Then truncate via L¹ approximation to the chart cost density.
For symmetric cutoff see compare.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT MeasureTheory Set Filter Metric
open scoped ENNReal unitInterval Topology

namespace Slice

universe u

private lemma mate {X : Type u} [MetricSpace X] [WSpace X] [Space X]
    [CompleteSpace X] [DiskSpace X] [PureSpace X] [Nonempty X]
    [FieldRecovery.PairedData.{u}] [FieldRecovery.Echo.{u}] [FieldRecovery.ExistenceOfSamples.{u}] [MeshCosts.Wash.{u}]
    {B : Form X} (hb : B.Valid) (hease : LocalCostLaws B) {U K} (hm : Mat U K)
    {h : ℂ → X} (hh : LocallyLipschitzOn U h) (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f, LocallyLipschitzOn U f → EqOn f h (U \ K) →
      -ε - C * (∫ z in K, dist (f z) (h z) ^ 2) ≤ FieldRecovery.diff B K h f := by
  obtain ⟨S, _, _, _, _, t, ht⟩ := FieldRecovery.Echo.tile.{u} K hm.cp
  let := borel S
  have : BorelSpace S := ⟨rfl⟩
  obtain ⟨H, hH, hHh⟩ := FieldRecovery.Echo.extend hm.op hm.cp hm.sub t ht hh
  let := MeshCosts.CuspComparison.of_prerequisites.{u}
  have := ((MeshCosts.Wash.bills hb.toLocal).hasPasteId hH).2
  obtain ⟨δ, hd, hu⟩ : ∃ δ : ℝ, 0 < δ ∧
      ∀ F, Lip F → FieldRecovery.due H - ε / 2 ≤
        FieldRecovery.due F + (B.bill id H).real {x | δ ≤ dist (F x) (H x)} := by
    rcases le_or_gt (FieldRecovery.due H) 0 with hh | hh
    · exact ⟨1, one_pos, fun _ _ => le_trans ((sub_le_self _ (by positivity)).trans hh)
        (add_nonneg ENNReal.toReal_nonneg measureReal_nonneg)⟩
    have lo := ((ENNReal.ofReal_lt_ofReal_iff hh).mpr (sub_lt_self _ (half_pos he))).trans_le
      ENNReal.ofReal_toReal_le
    obtain ⟨d, hd, hj⟩ := CompactSurfaceBounds.revet hb hH.continuous lo
    refine ⟨d, hd, fun F hF => ?_⟩
    have hm := FieldRecovery.PairedData.closed.finite hF
    rw [FieldRecovery.due, FieldRecovery.due, measureReal_def, ← ENNReal.toReal_add hm (measure_ne_top _ _)]
    exact (ENNReal.ofReal_le_iff_le_toReal
      (ENNReal.add_ne_top.mpr ⟨hm, measure_ne_top _ _⟩)).mp
      (hj H hH (fun _ => by simpa using hd) F hF).le
  have hi := hease.integr hm hh
  obtain ⟨b, hb', hb''⟩ := hi.exists_boundedContinuous_integral_sub_le (half_pos he)
  let C := ‖b‖ / δ ^ 2
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C, hC, fun f hf hfh => ?_⟩
  obtain ⟨F, hF, hFH, hFf, hdiff⟩ := FieldRecovery.Echo.replace hm.op hm.cp hm.sub t ht hh hf hfh hH hHh
  let V := {x | δ ≤ dist (F x) (H x)}
  suffices step : (B.bill id H).real V ≤
      ε / 2 + C * (∫ z in K, dist (f z) (h z) ^ 2) by
    rw [← hdiff B hb]
    unfold V at step
    linarith only [step, hu F hF]
  let e := K ∩ t ⁻¹' V
  have se : e ⊆ K := inter_subset_left
  have tv : t '' e = V := by
    refine Subset.antisymm (image_subset_iff.mpr inter_subset_right) fun x hx => ?_
    have : x ∈ t '' K := by
      by_contra hv
      exact hd.not_ge ((show δ ≤ dist (F x) (H x) from hx).trans_eq
        (by rw [hFH hv, dist_self]))
    obtain ⟨z, hz, rfl⟩ := this
    exact ⟨z, ⟨hz,hx⟩,rfl⟩
  have me : MeasurableSet e := ((t.continuousOn.mono ht).preimage_isClosed_of_isClosed
    hm.cp.isClosed (isClosed_le continuous_const (hF.continuous.dist hH.continuous))).measurableSet
  rw [← tv, FieldRecovery.AgreesOnChart.real_image hb.toLocal me (se.trans ht)
    (fun z hz => hHh z (se hz)) hH]
  apply le_trans _ (add_le_add_left hb' _)
  have ci : IntegrableOn (fun z => C * dist (f z) (h z) ^ 2) K :=
    ((((gap_loc hf hh).continuousOn.mono hm.sub).pow 2).integrableOn_compact hm.cp).const_mul C
  have bi : IntegrableOn (fun z => ‖B.cost h z - b z‖) K := (hi.sub hb'').norm
  rw [← integral_const_mul, ← integral_add bi ci]
  apply le_trans _ (setIntegral_mono_set (bi.add ci)
    (Eventually.of_forall fun z => add_nonneg (norm_nonneg _) (by positivity))
    (Eventually.of_forall fun x => @se x))
  refine setIntegral_mono_on (hi.mono_set se) ((bi.add ci).mono_set se)
    me fun z hz => ?_
  have dz : δ ≤ dist ((F ∘ t) z) ((H ∘ t) z) := hz.2
  rw [(hFf z hz.1).self_of_nhds, (hHh z hz.1).self_of_nhds] at dz
  change B.cost h z ≤ ‖B.cost h z - b z‖ + C * dist (f z) (h z) ^ 2
  nth_rw 1 [← sub_add_cancel (B.cost h z) (b z)]
  refine add_le_add (le_abs_self _) (le_trans
    ((le_abs_self (b z)).trans (b.norm_coe_le_norm z)) ?_)
  have : ‖b‖ = C * δ ^ 2 := (div_mul_cancel₀ _ (by positivity)).symm
  rw [this]
  gcongr

private lemma veil {L K : Set ℂ} (hc : IsCompact L) (hs : L ⊆ interior K) :
    ∃ (θ : ℂ → ℝ) (t : ℂ → I) (V : Set ℂ),
      ContDiff ℝ 1 θ ∧ LocallyLipschitz t ∧ (∀ z, (t z : ℝ) = Real.sin (θ z) ^ 2) ∧
      IsOpen V ∧ L ⊆ V ∧ (∀ z ∈ V, t z = 1) ∧ (∀ z ∉ K, t z = 0) := by
  obtain ⟨w, h1, h0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := 1)
    (modelWithCornersSelf ℝ ℂ) hc.isClosed hs
  obtain ⟨V, hOp, hL, hV⟩ := mem_nhdsSet_iff_exists.mp h1
  let θ (z : ℂ) := (Real.pi / 2) * w z
  let t (z : ℂ) : I := ⟨_, sq_nonneg _, Real.sin_sq_le_one (θ z)⟩
  have hh : ContDiff ℝ 1 θ :=
    contDiff_const.mul (contMDiff_iff_contDiff.mp w.contMDiff)
  refine ⟨θ, t, V, hh, (hh.sin.pow 2).locallyLipschitz, fun _ => rfl, hOp, hL, ?_, ?_⟩
  · intro z hz
    have : w z = 1 := hV hz
    ext
    simp [t, θ, this]
  · intro z hz; ext; simp [t, θ, h0 z hz]

lemma compare
    {X : Type u} [MetricSpace X] [WSpace X] [Space X]
    [CompleteSpace X] [DiskSpace X] [PureSpace X] [Nonempty X] [Rope.{u}]
    [FieldRecovery.PairedData.{u}] [FieldRecovery.Echo.{u}] [FieldRecovery.ExistenceOfSamples.{u}] [MeshCosts.Wash.{u}] (alg : MetricVelocity.Foundations.{0,0})
    {B : Form X} (hb : B.Valid) (hease : LocalCostLaws B) {U K} (hm : Mat U K)
    {L} (hc : IsCompact L) (hs : L ⊆ interior K)
    {h : ℂ → X} (hh : LocallyLipschitzOn U h) {ε : ℝ} (he : 0 < ε) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ f, LocallyLipschitzOn U f →
      pay B L h ≤ pay B K f + ε + A * (∫ z in K, dist (f z) (h z) ^ 2) := by
  obtain ⟨C, hC, mate⟩ := mate hb hease hm hh ε he
  obtain ⟨θ, t, V, hθ, ht, hsin, hop, hl, h1, h0⟩ := veil hc hs
  have hθc := (hθ.continuous_fderiv (by simp)).continuousOn (s := K)
  obtain ⟨R, hR⟩ := hm.cp.exists_bound_of_continuousOn hθc
  refine ⟨C + R ^ 2, by positivity, fun f hf => ?_⟩
  have tl := ht.locallyLipschitzOn (s := U)
  have wt := hθ.locallyLipschitz.locallyLipschitzOn (s := U)
  let a := FieldRecovery.meet h f t
  let b := FieldRecovery.meet f h t
  have tz : ∀ z ∈ U \ K, t z = 0 := fun z hz => h0 z hz.2
  have al : LocallyLipschitzOn U a := Rope.join hh hf tl hm.op
  have bl : LocallyLipschitzOn U b := Rope.join hf hh tl hm.op
  have sq (g) (hg : LocallyLipschitzOn U g) :
      ContinuousOn (fun z => dist (g z) (h z) ^ 2) K :=
    ((gap_loc hg hh).continuousOn.pow 2).mono hm.sub
  let D := ∫ z in K, dist (f z) (h z) ^ 2
  have low : -ε - C * D ≤ FieldRecovery.diff B K h a := by
    refine le_trans ?_ (mate a al fun z hz => by simp [a, FieldRecovery.meet, tz z hz])
    unfold D
    gcongr 2
    refine integral_mono ((sq _ al).integrableOn_compact hm.cp)
      ((sq _ hf).integrableOn_compact hm.cp) fun z => ?_
    simp only [a, FieldRecovery.meet, dist_chord_left]
    rw [dist_comm]
    gcongr
    · exact mul_nonneg (t z).2.1 dist_nonneg
    · exact mul_le_of_le_one_left dist_nonneg (t z).2.2
  have inner : pay B L h ≤ pay B K b := by
    have hlk := hs.trans interior_subset
    refine hease.pay_mono hm hh bl
      ⟨hm.op.inter hop, hc, subset_inter (hlk.trans hm.sub) hl⟩
      inter_subset_left hlk fun z hz => ?_
    simp [b, FieldRecovery.meet, h1 z hz.2]
  have pair : FieldRecovery.diff B K f b + FieldRecovery.diff B K h a ≤ R ^ 2 * D := by
    apply ((FieldRecovery.PairedData.chart hm.op hm.cp hm.sub).cut hb hb hf hh wt (fun z _ => hsin z) tz).trans
    calc
      _ = ∫ z in K, ‖fderiv ℝ θ z‖ ^ 2 * dist (f z) (h z) ^ 2 := by
        apply integral_congr_ae
        filter_upwards [hm.dir_ae alg wt] with z hz
        rw [hz.2]
        unfold FieldRecovery.gap
        ring
      _ ≤ _ := by
        unfold D
        rw [← integral_const_mul]
        refine setIntegral_mono_on
          (((hθc.norm.pow 2).mul (sq _ hf)).integrableOn_compact hm.cp)
          (((sq _ hf).const_mul _).integrableOn_compact hm.cp)
          hm.cp.measurableSet (fun z hz => ?_)
        gcongr
        exact hR z hz
  apply inner.trans
  change pay B K b ≤ pay B K f + ε + (C + R ^ 2) * D
  unfold pay
  unfold FieldRecovery.diff at low pair
  linarith only [low, pair]

end Slice

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
