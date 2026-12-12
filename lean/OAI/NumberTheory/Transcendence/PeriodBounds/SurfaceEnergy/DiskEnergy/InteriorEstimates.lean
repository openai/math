module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.DiskEnergy
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.SurfaceMeasures
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.ChartContraction
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus.DirichletIntegral
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.LipschitzFields
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.PullbackTensor
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.FlatInterpolation

/-!
# Interior error from small cost

Energy bound, by clipped symmetric comparison.
Cf. Heat.Clip, in particular mate; we use the same folding swap.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

universe v
local notation "D" => closedBall (0 : ℂ) 1
local notation "A" => ball (0 : ℂ) 1

theorem DiskEnergyBounds.of_prerequisites : DiskEnergyBounds.{v} where
  cost {_} _ _ _ {B} hB {f} hf b := by
    have hl := hf.mono ball_subset_closedBall

    have ae : D =ᵐ[volume] interior D :=
      (interior_ae_eq_of_null_frontier (by
        rw [frontier_closedBall _ one_ne_zero, Measure.addHaar_sphere])).symm
    have de : IntegrableOn (dirichlet 1 f) A :=
      ((locallyIntegrableOn_dirichlet_one ae hf).integrableOn_isCompact
        (isCompact_closedBall ..)).mono_set ball_subset_closedBall
    have β : IntegrableOn (B.beta f) A := by
      refine de.integrable.mono' (hB.aemeasurable isOpen_ball hl).aestronglyMeasurable ?_
      exact (hB.le isOpen_ball hl).mono (fun _ hz => hz.trans (mapJac_le_dirichlet_one ..))
    exact ⟨de.add β, de, β, congrArg (· / b^2) (integral_add de β)⟩

namespace DiskData
open FieldRecovery

variable {X : Type v} [MetricSpace X] [WSpace X] [Space X]
  {B : Form X} {b : ℝ} {f : ℂ → X} {u : C(Circle, X)} {M : ℝ}

theorem M_nonneg (hp : DiskData B b f u M) : 0 ≤ M := by
  simpa using ((div_nonneg dist_nonneg hp.pos.le).trans
    (hp.lip (mem_closedBall_self zero_le_one) (show 1 ∈ D by simp)))

theorem lip_disk (hp : DiskData B b f u M) :
    LipschitzOnWith ⟨b*M, mul_nonneg hp.pos.le hp.M_nonneg⟩ f D :=
  LipschitzOnWith.of_dist_le_mul fun _ hz _ hw =>
    (mul_assoc b M _).symm ▸ ((div_le_iff₀' hp.pos).mp (hp.lip hz hw))

private theorem grounds [WeakCalculus.Scalar] {v : ℂ → ℝ} (hv : LocallyLipschitzOn A v)
    {K : Set ℂ} (hk : IsCompact K) (hs : K ⊆ A) (h : EqOn v 0 Kᶜ) :
    LocallyLipschitz v ∧
    Integrable (fun z => ‖fderiv ℝ v z‖ ^ 2) ∧
    (∫ z, ‖fderiv ℝ v z‖ ^ 2) / 2 = energy 1 v K := by
  refine ⟨fun z => ?_, ?_⟩
  · by_cases hz : z ∈ K
    · simpa [isOpen_ball.nhdsWithin_eq (hs hz)] using hv (hs hz)
    · exact ⟨0, Kᶜ, hk.isClosed.isOpen_compl.mem_nhds hz, fun _ hx _ hy => by simp [h hx,h hy]⟩
  have fine := WeakCalculus.Scalar.fine isOpen_ball hv
  have zero (z : ℂ) (hz : z ∉ K) : ‖fderiv ℝ v z‖ ^ 2 = 0 := by
    have e : v =ᶠ[𝓝 z] 0 := (hk.isClosed.isOpen_compl.eventually_mem hz).mono fun _ hy => h hy
    simp [e.fderiv_eq]
  refine ⟨(fine.sq.integrableOn_compact_subset hs hk).integrable_of_forall_notMem_eq_zero zero, ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero zero, ← integral_div]
  exact integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset hs fine.diff).mono
    fun _ hz => (dirichlet_real_one hz).symm)

/-- Heat clipping hypothesis. -/
@[expose] def Fold : Prop :=
  ∀ δ > (0:ℝ), ∃ s : ℝ → I, LocallyLipschitz s ∧
      (∀ x, x ≤ δ → s x = 0) ∧
      (∀ x, (1 - 2 * (s x : ℝ)) * x = δ - |x - δ|) ∧
      (∀ x, (1 - (s x : ℝ)) * x ≤ δ)

variable [CompleteSpace X] [DiskSpace X] [PureSpace X]
  [PairedData.{v}] [ChartContraction.{v}] [DiskEnergyBounds.{v}] [MeshCosts.Wash.{v}] [WeakCalculus.Scalar]

theorem clipped (H : Fold) (hp : DiskData B b f u M) {δ : ℝ} (hd : 0 < δ) :
    ∃ v : ℂ → ℝ, LocallyLipschitz v ∧
      (∀ z ∈ A, dist (f z) (CAT.fill u z) - δ ≤ v z) ∧
      (∀ z ∉ A, v z = 0) ∧
      Integrable (fun z => ‖fderiv ℝ v z‖ ^ 2) ∧
      (∫ z, ‖fderiv ℝ v z‖ ^ 2) / 2 ≤ b^2 * rescaledCost B b f := by
  classical
  let g := CAT.fill u
  have : Nonempty X := ⟨f 0⟩
  have fs : LocallyLipschitzOn D f := fun _ _ => ⟨_,_,self_mem_nhdsWithin,hp.lip_disk⟩
  have hf := fs.mono ball_subset_closedBall
  have hg : LocallyLipschitzOn A g := by
    refine locallyLipschitz_disk u (L := ⟨b*M,mul_nonneg hp.pos.le hp.M_nonneg⟩)
      (LipschitzWith.of_dist_le_mul fun z w => ?_)
    rw [← hp.rim, ← hp.rim]
    exact hp.lip_disk.dist_le_mul _ (sphere_subset_closedBall z.prop) _
      (sphere_subset_closedBall w.prop)
  obtain ⟨s, hs, sz, eq, near⟩ := H δ hd
  let d := gap f g
  let t := (A).piecewise (s ∘ d) 0
  have on {z} (hz : z ∈ A) : t z = s (d z) := (A).piecewise_eq_of_mem _ _ hz
  have ht : LocallyLipschitzOn A t := by
    rw [locallyLipschitzOn_iff_restrict,
      show (A).domRestrict t = s ∘ ((A).domRestrict d) from funext fun z => on z.prop]
    exact hs.comp (gap_local hf hg).restrict
  let K := D ∩ d ⁻¹' Ici δ
  have cd : ContinuousOn d D := continuous_dist.comp_continuousOn
    (hp.lip_disk.continuousOn.prodMk (continuousOn_fill u))
  have hk : IsCompact K := (isCompact_closedBall ..).of_isClosed_subset
    (cd.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Ici) inter_subset_left
  have sub : K ⊆ A := by
    rintro z ⟨hz,high⟩
    refine (mem_closedBall.mp hz).lt_of_ne fun e => ?_
    have he : f z = g z :=
      (hp.rim ⟨z,e⟩).trans (fill_circle u ⟨z,e⟩).symm
    exact hd.not_ge ((show δ ≤ dist (f z) (g z) from high).trans_eq (dist_eq_zero.mpr he))
  have tz (z : ℂ) (hz : z ∉ K) : t z = 0 := by
    by_cases h : z ∈ A
    · exact (on h).trans (sz _ (le_of_not_ge fun he => hz ⟨ball_subset_closedBall h, he⟩))
    · simp [t, h]
  have swing : diff B K f (meet f g t) + diff B K g (meet g f t) ≤ 0 := by
    apply ChartContraction.contract isOpen_ball hk sub hp.valid hp.valid hf hg ht (fun z hz => tz z hz.2)
    intro x hx y hy
    rw [signed, signed, on hx, on hy, eq, eq, dist_sub_left]
    simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub (d x - δ) (d y - δ)
  have hl := meet_local hg hf ht
  let v := gap g (meet g f t)
  have update (z) (hz : z ∉ K) : meet g f t z = g z := by simp [meet, tz z hz]
  have zero (z) (hz : z ∉ K) : v z = 0 := dist_eq_zero.mpr (update z hz).symm
  obtain ⟨lip,inte,e⟩ := grounds (gap_local hg hl) hk sub (fun _ hz => zero _ hz)
  refine ⟨v, lip, fun z hz => ?_, fun z hz => zero z (mt (@sub z) hz), inte, e.trans_le ?_⟩
  · change d z - δ ≤ dist (g z) (meet g f t z)
    rw [meet, on hz, dist_comm, dist_chord_left, dist_comm (g z)]
    change _ ≤ _ * d z
    linarith [near (d z)]
  apply ((PairedData.chart isOpen_ball hk sub).minimal hp.valid hg hl
    ((wholo_fill u).mono ball_subset_closedBall) (fun z hz => update z hz.2)).trans
  refine (le_neg_add_iff_add_le.mpr swing).trans ?_
  rw [add_zero, diff, neg_sub, rescaledCost, mul_div_cancel₀ _ (pow_ne_zero _ hp.pos.ne')]
  have wash := MeshCosts.Wash.bills hp.valid.toLocal
  have nn := (wash.range isOpen_ball (meet_local hf hg ht)).mono (fun _ hz => hz.1)
  exact (sub_le_self _ (integral_nonneg_of_ae
    (ae_restrict_of_ae_restrict_of_subset sub nn))).trans (setIntegral_mono_set
      (DiskEnergyBounds.cost hp.valid.toLocal fs b).1
      ((wash.range isOpen_ball hf).mono fun _ hz => hz.1) (Eventually.of_forall sub))

end DiskData
end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
