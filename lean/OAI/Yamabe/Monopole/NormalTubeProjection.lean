module

public import OAI.Yamabe.Monopole.OrbitSets
public import OAI.Yamabe.Monopole.SpinorAct
public import OAI.Yamabe.Monopole.NearestPoint
import OAI.Yamabe.Monopole.NormalTubeAction

namespace OAI

noncomputable section
open Set Function Filter Metric
open scoped Topology ContDiff RealInnerProductSpace

/-!
Uniform radii over a finite family of compact orbits.
-/

namespace Yamabe.Monopole.NormalTube.Representation

variable {G L E : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [CompactSpace G] [IsTopologicalGroup G]
variable (R : Representation G L E)

private theorem act_tangent (g : G) (x : E) (v : L) :
    R.act g (R.differential x v) ∈ R.tangent (R.act g x) := by
  let f : L → E := fun z => R.act g (R.act (R.exp z) x)
  have h0 : f 0 = R.act g x := by simp only [f, R.exp_zero, R.act_one]
  have hs : ContDiffAt ℝ ∞ f 0 :=
    ((R.act g).contDiff.comp (R.smooth.clm_apply contDiff_const)).contDiffAt
  have ho : ∀ᶠ z in 𝓝 0, f z ∈ R.orbit (f 0) := by
    rw [h0, R.orbit_eq (R.act_mem_orbit g x)]
    exact Eventually.of_forall fun _ => R.act_mem _ (R.act_mem_orbit ..)
  obtain ⟨a, ha, ha0, he⟩ := R.exists_lift le_rfl hs ho
  rw [h0] at he
  have hd : HasFDerivAt f ((R.act g).comp (R.differential x)) 0 :=
    (R.act g).hasFDerivAt.comp 0 (R.hasFDerivAt_act _)
  have hb := R.hasFDerivAt_act (R.act g x)
  rw [← ha0] at hb
  have he' := hd.unique
    ((hb.comp 0 (ha.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq he)
  exact ⟨fderiv ℝ a 0 v, DFunLike.congr_fun he'.symm v⟩

omit [FiniteDimensional ℝ E] [CompactSpace G] [IsTopologicalGroup G] in
private theorem act_norm (g : G) (x : E) : ‖R.act g x‖ = ‖x‖ := by
  simpa using (R.isometry g).dist_eq x 0

private theorem normal_back (g : G) (x w : E)
    (hn : w ∈ (R.tangent (R.act g x))ᗮ) :
    R.act g⁻¹ w ∈ (R.tangent x)ᗮ := by
  let f : E →ₗᵢ[ℝ] E := ⟨(R.act g).toLinearMap, R.act_norm g⟩
  rintro _ ⟨v, rfl⟩
  change ⟪R.differential x v, R.act g⁻¹ w⟫ = 0
  rw [← f.inner_map_map]
  change ⟪R.act g _, R.act g (R.act g⁻¹ w)⟫ = 0
  rw [R.act_act_inv]
  exact hn _ (R.act_tangent ..)

variable {ι : Type*} [Finite ι]

theorem uniform_normal (x : ι → E) :
    ∃ r > 0, ∀ i v w, v ∈ R.orbit (x i) → w ∈ (R.tangent v)ᗮ → ‖w‖ < r →
      infDist (v + w) (R.orbit (x i)) = ‖w‖ ∧
      HasUniqueNearestPoint (R.orbit (x i)) (v + w) ∧
      nearestPoint (R.orbit (x i)) (v + w) = v := by
  have loc : ∀ᶠ n in 𝓝 (0 : E), ∀ i, n ∈ (R.tangent (x i))ᗮ →
      HasUniqueNearestPoint (R.orbit (x i)) (x i + n) ∧ nearestPoint (R.orbit (x i)) (x i + n) = x i := by
    rw [eventually_all]
    intro i
    have ht : Tendsto (x i + ·) (𝓝 (0 : E)) (𝓝 (x i)) := by
      simpa using! (continuous_const.add continuous_id : Continuous (x i + ·)).tendsto 0
    filter_upwards [ht.eventually (R.eventually_contDiffAt_nearestPoint (x i)),
      ht.eventually (R.eventually_nearestPoint_normal (x i))] with n ha hb hn
    exact ⟨ha.1, hb (by rwa [add_sub_cancel_left])⟩
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.mp loc
  refine ⟨r, hr, ?_⟩
  rintro i _ w ⟨g, rfl⟩ hn hw
  obtain ⟨hg, hf⟩ := hr' (by rwa [dist_zero_right, R.act_norm]) i
    (R.normal_back g (x i) w hn)
  have hg' := hg.map (R.isometry g) (R.image_orbit g (x i))
  have hf' := hg.map_nearestPoint (R.isometry g) (R.image_orbit g (x i))
  rw [hf] at hf'
  rw [map_add, R.act_act_inv] at hg' hf'
  exact ⟨by rw [← hg'.dist_eq, hf', dist_eq_norm, add_sub_cancel_left], hg', hf'⟩

private theorem finite_radius {p : ι → ℝ → Prop}
    (mono : ∀ i a b, a < b → p i b → p i a)
    (h : ∀ i, ∃ r > 0, p i r) :
    ∃ r > 0, ∀ i, p i r := by
  have hp : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ i, p i r := by
    rw [eventually_all]
    intro i
    obtain ⟨r, hr, hr'⟩ := h i
    filter_upwards [gt_mem_nhds hr] with t ht using mono i t r ht hr'
  have ht : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  exact (ht.and (hp.filter_mono nhdsWithin_le_nhds)).exists

theorem uniform_tube (x : ι → E) :
    ∃ r > 0, ∀ i y, infDist y (R.orbit (x i)) < r →
      HasUniqueNearestPoint (R.orbit (x i)) y ∧ ContDiffAt ℝ ∞ (nearestPoint (R.orbit (x i))) y := by
  apply finite_radius
  · exact fun _ _ _ hab hb y hy => hb y (hy.trans hab)
  · exact fun i => R.exists_tube (x i)

theorem uniform_dist (x : ι → E) :
    ∃ r > 0, ∀ i y, infDist y (R.orbit (x i)) < r →
      ContDiffAt ℝ ∞ (fun z => infDist z (R.orbit (x i)) ^ 2) y := by
  obtain ⟨r, hr, ht⟩ := R.uniform_tube x
  refine ⟨r, hr, fun i y hy => ?_⟩
  apply ((contDiffAt_id.sub (ht i y hy).2).norm_sq ℝ).congr_of_eventuallyEq
  filter_upwards [(continuous_infDist_pt (R.orbit (x i))).continuousAt (gt_mem_nhds hy)]
    with z hz
  simp only [← (ht i z hz).1.dist_eq, dist_eq_norm, id]

end Yamabe.Monopole.NormalTube.Representation

public section

namespace Yamabe.Monopole.NormalTube.OrbitModel

theorem exists_tube :
    ∃ r > 0, ∀ (i : CalibratedOrbit) (v : Spinor), infDist v i.orbit < r →
      HasUniqueNearestPoint i.orbit v ∧ ContDiffAt ℝ ∞ (nearestPoint i.orbit) v :=
  rep.uniform_tube CalibratedOrbit.v

theorem exists_smooth_infDist_sq :
    ∃ r > 0, ∀ (i : CalibratedOrbit) (v : Spinor), infDist v i.orbit < r →
      ContDiffAt ℝ ∞ (fun x => infDist x i.orbit ^ 2) v :=
  rep.uniform_dist CalibratedOrbit.v

theorem exists_normal :
    ∃ r > 0, ∀ (i : CalibratedOrbit) (v w : Spinor), v ∈ i.orbit →
      (∀ T, ⟪Spinor.act T v, w⟫ = 0) → ‖w‖ < r →
      infDist (v + w) i.orbit = ‖w‖ ∧ HasUniqueNearestPoint i.orbit (v + w) ∧ (nearestPoint i.orbit) (v + w) = v := by
  obtain ⟨r, hr, ht⟩ := rep.uniform_normal CalibratedOrbit.v
  refine ⟨r, hr, ?_⟩
  intro i v w hv hn hw
  exact ht i v w hv (by
    rintro _ ⟨T, rfl⟩
    change ⟪rep.differential v T, w⟫ = 0
    rw [rep_diff]
    exact hn T) hw

theorem normal_rep (i : CalibratedOrbit) (v : Spinor) :
    ∃ (g : CoveringGaugeGroup) (w : Spinor),
      v = Spinor.gaugeLift0 g (i.v + w) ∧
      ‖w‖ = infDist v i.orbit ∧
      ∀ T, ⟪Spinor.act T i.v, w⟫ = 0 := by
  obtain ⟨p, hp⟩ := exists_near (rep.isCompact_orbit i.v) ⟨_, rep.mem_orbit_self _⟩ v
  obtain ⟨g, rfl⟩ := hp.1
  let w := rep.act g⁻¹ v - i.v
  have hn := hp.map (rep.isometry g⁻¹) (rep.image_orbit g⁻¹ i.v)
  rw [rep.act_inv_act] at hn
  refine ⟨g, w, ?_, ?_, fun T => ?_⟩
  · change v = rep.act g (i.v + (rep.act g⁻¹ v - i.v))
    rw [add_sub_cancel, rep.act_act_inv]
  · change ‖rep.act g⁻¹ v - i.v‖ = infDist v (rep.orbit i.v)
    rw [← hp.dist_eq, ← (rep.isometry g⁻¹).dist_eq v, rep.act_inv_act, dist_eq_norm]
  · rw [← rep_diff]
    exact rep.normal hn _ (rep.differential_mem ..)

end Yamabe.Monopole.NormalTube.OrbitModel

end
end
end OAI

namespace OAI

/-! Nearest projection to the calibrated orbits. -/

public section
noncomputable section

open Metric
open scoped ContDiff RealInnerProductSpace

namespace Yamabe.Monopole.CalibratedOrbit

/-- See `Yamabe.Monopole.NormalTube.nearestPoint`. -/
abbrev nearestPoint (i : CalibratedOrbit) : Spinor → Spinor := NormalTube.nearestPoint i.orbit

/-- There is a unique closest point. -/
abbrev HasUniqueNearestPoint (i : CalibratedOrbit) : Spinor → Prop :=
    NormalTube.HasUniqueNearestPoint i.orbit

variable {i j : CalibratedOrbit} {v : Spinor}

theorem nearestPoint_mem_orbit (hv : i.HasUniqueNearestPoint v) : i.nearestPoint v ∈ i.orbit :=
    NormalTube.HasUniqueNearestPoint.mem hv

theorem nearestPoint_eq_self (hv : v ∈ i.orbit) : i.nearestPoint v = v :=
    NormalTube.nearestPoint_eq_self hv

theorem nearestPoint_map (hv : i.HasUniqueNearestPoint v) {f : Spinor → Spinor}
    (hf : Isometry f) (hs : f '' i.orbit = j.orbit) :
    j.nearestPoint (f v) = f (i.nearestPoint v) :=
  NormalTube.HasUniqueNearestPoint.map_nearestPoint hv hf hs

theorem exists_tube :
    ∃ r > 0, ∀ (i : CalibratedOrbit) (v : Spinor), infDist v i.orbit < r →
      i.HasUniqueNearestPoint v ∧ ContDiffAt ℝ ∞ i.nearestPoint v :=
  NormalTube.OrbitModel.exists_tube

theorem exists_smooth_infDist_sq :
    ∃ r > 0, ∀ (i : CalibratedOrbit) (v : Spinor), infDist v i.orbit < r →
      ContDiffAt ℝ ∞ (fun x => infDist x i.orbit ^ 2) v :=
  NormalTube.OrbitModel.exists_smooth_infDist_sq

theorem exists_normal :
    ∃ r > 0, ∀ (i : CalibratedOrbit) (v w : Spinor), v ∈ i.orbit →
      (∀ T, ⟪Spinor.act T v, w⟫ = 0) → ‖w‖ < r →
      infDist (v + w) i.orbit = ‖w‖ ∧ i.HasUniqueNearestPoint (v + w) ∧ i.nearestPoint (v + w) = v :=
  NormalTube.OrbitModel.exists_normal

theorem normal_rep (i : CalibratedOrbit) (v : Spinor) :
    ∃ (g : CoveringGaugeGroup) (w : Spinor),
      v = Spinor.gaugeLift0 g (i.v + w) ∧
      ‖w‖ = infDist v i.orbit ∧
      ∀ T, ⟪Spinor.act T i.v, w⟫ = 0 :=
  NormalTube.OrbitModel.normal_rep i v

end Yamabe.Monopole.CalibratedOrbit

end

end

end OAI
