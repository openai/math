module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.SamplingLimits
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.ScalarEvaluation
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.DifferentialSampling
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.MeshDensities

/-!
# Evaluating all doubles

Metric differentiation across a refining mesh. Integrate the
normalized costs as step functions. Limits as in *Arithmetic estimates* C.13,
using the FlatCostComparison approximation directly on sequences of crops
around one point.

Uses and adapts the step-function procedure (over_mem, scatter, etc.)
in SurfaceEnergy.MeshCosts.Scatter within this project.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
open SurfaceMetric MetricMesh OAI.NumberTheory.Transcendence.Schanuel CAT Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal
universe u

private abbrev V := volume.real patch

private lemma histogram {n} (a : Panel n → ℝ) :
    let F := fun z => a (MeshCosts.over n z) / MetricMesh.step n ^ 2
    IntegrableOn F patch ∧
    ∫ z in patch, F z = V * ∑' v, a v := by
  intro F
  have eq (v : Panel n) :
      F =ᵐ[volume.restrict v.piece] fun _ => a v / MetricMesh.step n ^ 2 := by
    filter_upwards [MeshCosts.over_panel v] with z e
    dsimp [F]; rw [e]
  have i : IntegrableOn F patch := by
    rw [← Panel.iUnion_piece n, integrableOn_finite_iUnion]
    exact fun v => Integrable.congr (integrableOn_const v.isCompact.measure_lt_top.ne) (eq v).symm
  refine ⟨i,?_⟩
  rw [Panel.integral_eq_sum i n, tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [integral_congr_ae (eq v), setIntegral_const, smul_eq_mul, v.volumeReal_piece]
  have := (step_pos n).ne'
  unfold V
  field_simp

private lemma crop_over (n : ℕ) {x} (hx : x ∈ patch) :
    Crop patch x (MetricMesh.step n) (MeshCosts.over n x).map := by
  generalize hv : MeshCosts.over n x = v
  obtain ⟨t,ht,rfl⟩ := (hv ▸ MeshCosts.over_mem n hx : x ∈ v.piece)
  refine ⟨_,ht,v.scale / MetricMesh.step n,?_,fun z => ?_⟩
  · rw [abs_div,v.abs_scale,abs_of_pos (step_pos _),div_self (step_pos _).ne']
  · rw [smul_smul, mul_div_cancel₀ _ (step_pos _).ne', ← v.map_sub, add_sub_cancel]

private lemma clothed {g : Cloth Bool} (hg : g.Smooth) {δ : ℝ} (hd : 0 < δ) {x} (hx : x ∈ patch) :
    ∀ᶠ n in atTop, ∀ i, ∀ z ∈ patch, dist (zoomCloth g (MeshCosts.over n x) i z) (g i x) ≤ δ := by
  refine eventually_all.mpr fun i => ?_
  obtain ⟨d,p,h⟩ := Metric.continuousWithinAt_iff.mp ((hg.contDiff i).continuousOn x hx) δ hd
  filter_upwards [tendsto_step.eventually (gt_mem_nhds (half_pos p))] with n hn
  intro z hz
  let v := MeshCosts.over n x
  refine (h (v.mapsTo hz)
    ((v.dist_le ⟨_,hz,rfl⟩ (MeshCosts.over_mem n hx)).trans_lt ?_)).le
  linarith only [hn]

attribute [local instance] Fresh.pure

private abbrev bill {Y : Type*} [MetricSpace Y] [WSpace Y] [Space Y]
    (R : Formula) (b : Bool) (g : Cloth Bool) (m : ℕ) (n : ℕ) (x : ℂ) :
    (Bool × Panel m → Y) → ℝ :=
  tariff R ((Mesh.pair b).refine m) (loom (zoomCloth g (MeshCosts.over n x)) m)

variable {X : Type u} [MetricSpace X] [WSpace X] [Space X]
  [CompleteSpace X] [DiskSpace X] [Nonempty X] [PureSpace X] {f : ℂ → X} {L : ℝ≥0}
  {g : Cloth Bool} {K A c : ℝ}

private lemma crop_sum [Charge.{u}] [Charge.{0}] [Fresh] [FlatCostComparison.{0,u}] [Spring.{u,u}]
    [MeshCosts.CuspComparison.{u}] [MeshCosts.ConformalMeshes] [MeshEnergyBounds]
    {R : Formula} (hR : Recipe K A c R)
    (hg : Tuned K g) (hf : LipschitzOnWith L f patch)
    {b : Bool} {m : ℕ} {ε : ℝ} (he : 0 < ε)
    (test : ∀ᵐ x ∂volume.restrict patch, ∃ (d : ℕ) (l : ℂ →L[ℝ] EuclideanSpace ℝ (Fin d)),
      HasMDAt f (fun v => ‖l v‖) x ∧ Function.Surjective l ∧
      ∀ᶠ n in atTop,
        |(∑ j, bead R b (zoomCloth g (MeshCosts.over n x)) (nib l j) m) -
            V * (dirichlet (g false) f x + dirichlet (g true) f x)| ≤ ε) :
    ∀ᶠ n in atTop,
      dist (pearl R b g f m n) (energy (g false) f patch + energy (g true) f patch) < 2 * ε := by
  let q := fun x => V * (dirichlet (g false) f x + dirichlet (g true) f x)
  have i (b) := (MeshCosts.CuspComparison.dir (hg b).1 ⟨_,hf⟩).integrable
  have iq : IntegrableOn q patch := ((i false).add (i true)).const_mul _
  have w : 0 < Real.log 16 := recipe_width_pos
  have matched (n) (x) :
      Matched (Real.log 16) (bill (Y := X) R b g m n x) (bill R b g m n x) := by
    have tune := (hg.zoom (MeshCosts.over n x)).refine m
    obtain ⟨S,_,_,_,_,P,B,sits⟩ := (hR.pack _ tune).make
      ((Mesh.closed_pair b).refine m) tune.smooth
    have r := rig B.toPresents w sits
    exact ⟨S, _, _, inferInstance, B.toPresents.compact, P, r.legal, r.width,
      funext (fun z => tariff_eq B sits z), funext (fun z => tariff_eq B sits z)⟩
  have hist (n) := histogram (fun v : Panel n => bead R b (zoomCloth g v) (f ∘ v.map) m)
  refine (loupe w isCompact_patch (fun _ hx _ hy => dist_le_two hx hy)
    volumeReal_patch_pos hf
    (z := fun j : Bool × Panel m => j.2.map core)
    (fun j => j.2.mapsTo core_mem) step_pos tendsto_step (fun _ hx n => crop_over n hx)
    (fun x _ n => (MeshCosts.over n x).mapsTo)
    (fun x _ n => matched n x)
    (fun n => (hist n).1) (.of_forall fun _ _ => rfl)
    iq he ?_).mono ?_
  · filter_upwards [test] with x hx
    obtain ⟨d,l,h⟩ := hx
    exact ⟨Fin d,inferInstance,l,h⟩
  · intro n hn
    dsimp only [q] at hn
    have pos : 0 < V := volumeReal_patch_pos
    rw [(hist n).2, integral_const_mul, integral_add (i _) (i _),
      ← mul_sub, abs_mul, abs_of_pos pos, mul_comm _ (volume.real patch)] at hn
    rw [Real.dist_eq]
    exact lt_of_mul_lt_mul_left hn pos.le

theorem SamplingLimits.of_prerequisites [Charge.{u}] [Charge.{0}] [Fresh] [FlatCostComparison.{0,u}] [Spring.{u,u}]
    [MeshCosts.CuspComparison.{u}] [MeshCosts.ConformalMeshes] [MeshEnergyBounds] [Digest.{u}] [Glint] : SamplingLimits.{u} where
  reap {_ _ _ _ _ _ _ _ _ _} R hR {g} hg b {f L} hf := by
    let D := ⋃ i, g i '' patch
    have compactD : IsCompact D :=
      isCompact_iUnion fun i => isCompact_patch.image_of_continuousOn
        (hg.smooth.contDiff i).continuousOn
    have pos : ∀ a ∈ D, 0 < a.det := by
      intro a ha
      obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.mp ha
      exact hg.smooth.pos i _ hx
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    obtain ⟨δ,hd,h⟩ := Glint.scalar hR b L
      (show 0 < ε/2/2 by positivity) compactD pos
    rw [eventually_curry_iff]
    filter_upwards [hR,h] with c recp od
    rw [eventually_curry_iff]
    filter_upwards [od] with m est
    refine (crop_sum (b := b) (m := m) recp hg hf (half_pos he) ?_).mono (fun n hn => ?_)
    · filter_upwards [Digest.linear hf, ae_restrict_mem measurableSet_patch] with x res hx
      obtain ⟨d,dim,l,md,onto,bound,parts⟩ := res
      refine ⟨d,l,md,onto,?_⟩
      filter_upwards [clothed hg.smooth hd hx] with n near
      rw [parts,parts, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum
        (g := fun _ => ε/2/2) (fun j _ => ?_)).trans ?_)
      · rw [mul_add, add_comm]
        have r := est (hg.zoom _) (fun i => mem_iUnion.mpr ⟨i,x,hx,rfl⟩) near _ (bound j)
        rw [Fintype.sum_bool] at r
        exact r
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right
          (show (d:ℝ) ≤ 2 by exact_mod_cast dim) (by positivity)).trans_eq (by ring)
    · exact hn.trans_eq (by ring)
end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
