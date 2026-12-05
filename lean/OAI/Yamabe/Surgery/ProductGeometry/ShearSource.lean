module

public import OAI.Yamabe.Surgery.ProductGeometry.ShearDrift
public import OAI.Yamabe.Manifolds.SmoothWithin.TangentMap
public import OAI.Yamabe.Manifolds.Bundle.Bundle
import OAI.Yamabe.Manifolds.Bundle.VectorSections
import OAI.Yamabe.Manifolds.TorusFlat
public import OAI.Yamabe.Surgery.ProductGeometry.ShearPanel
import OAI.Yamabe.Surgery.ProductGeometry.ShearNormal
import OAI.Yamabe.Surgery.CoframeBounds
import OAI.Yamabe.Surgery.CalibrationBounds
import OAI.Yamabe.Surgery.CoframeRegularity
public import OAI.Yamabe.Surgery.ProductGeometry.CollarsSourceProperties
import OAI.Yamabe.Manifolds.TorusDifferential

namespace OAI

/-!
# Local estimates for the Hamiltonian drift

Comparisons use smooth metrics, *not* the raw coordinate norms
on tangent spaces of X (which need not vary continuously).
-/

noncomputable section

namespace Yamabe.Surgery.ProductGeometry.Shear
open Manifolds Filter Topology
open scoped Yamabe.NormedInstances ContDiff
set_option maxSynthPendingDepth 8

section

variable {X E : Type*} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [RegularModel X ⊤]
variable {Y F : Type*} [TopologicalSpace Y] [Space Y] [Model Y F]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [RegularModel Y ⊤]
variable {g : X → Gram E} {h : Y → Gram F}
variable {x : X} {f : X → Y}

private lemma pullField_va (hf : SmoothAt ⊤ f x)
    (hh : (tangentBundle Y).SmoothFiberMetricAt ⊤ h (f x)) :
    (tangentBundle X).gram.SmoothSectionAt ⊤ (fun z => (h (f z)).pull (diff f z)) x :=
  (hh.comp hf (Set.mapsTo_univ ..)).smoothSectionWithin.gram_pull (hf.smoothSectionAt_diff le_top)

private lemma dominates [FiniteDimensional ℝ E]
    (hf : SmoothAt ⊤ f x) (hg : (tangentBundle X).SmoothFiberMetricAt ⊤ g x) (hh : (tangentBundle Y).SmoothFiberMetricAt ⊤ h (f x)) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ z in 𝓝 x, ∀ v, h (f z) (diff f z v) (diff f z v) ≤ K * g z v v := by
  simpa only [Set.insert_eq_of_mem (Set.mem_univ _), nhdsWithin_univ] using!
    hg.dominates (pullField_va hf hh)

private lemma cross_ga {z : X × Y} (hg : (tangentBundle X).SmoothFiberMetricAt ⊤ g z.1)
    (hh : (tangentBundle Y).SmoothFiberMetricAt ⊤ h z.2) :
    (tangentBundle (X × Y)).SmoothFiberMetricAt ⊤ (fun p => (g p.1).cross (h p.2)) z := by
  constructor
  · have hadd := (pullField_va (x := z) smoothAt_fst hg).add (pullField_va smoothAt_snd hh)
    simp only [diff_prod1, diff_prod2] at hadd
    exact hadd
  · have hg' := (hg.comp (smoothAt_fst (p := z)) (Set.mapsTo_univ ..)).2
    have hh' := (hh.comp (smoothAt_snd (p := z)) (Set.mapsTo_univ ..)).2
    exact (hg'.and hh').mono fun _ hp => hp.1.cross hp.2

end

variable {X : Type*} [TopologicalSpace X] [Space X] [Model X Plane] [RegularModel X ⊤]
  {w : X → Alternating Plane ℝ 2} {a : X → UnitAddCircle} {m g : X → Gram Plane}
  {x : X}

private lemma sq_std (t : ℝ) : Gram.std ℝ t t = t ^ 2 := by simp [sq]

public lemma angularDerivativeBound_near (ha : SmoothAt ⊤ a x) (hg : (tangentBundle X).SmoothFiberMetricAt ⊤ g x) :
    ∃ L, 1 ≤ L ∧ ∀ᶠ y in 𝓝 x, HasAngularDerivativeBound a g L y := by
  have ha' : (tangentBundle UnitAddCircle).SmoothFiberMetricAt ⊤ (fun _ => Gram.std ℝ) (a x) := by
    rw [tangentBundle_circle]; exact Bundle.smoothFiberMetricWithin_const (.std _)
  simpa only [HasAngularDerivativeBound, sq_std] using dominates ha hg ha'

public lemma moving_local [T2Space X] (hw : Darboux w) (ha : Smooth ⊤ a)
    (hm : (tangentBundle X).SmoothFiberMetricAt ⊤ m x) (hg : (tangentBundle X).SmoothFiberMetricAt ⊤ g x) :
    ∃ K, 1 ≤ K ∧ ∀ᶠ p in 𝓝 (0,x), Moving w a m g K p := by
  have hs := (hw.local_hflow ha x).1
  have hg' : (tangentBundle X).SmoothFiberMetricAt ⊤ g (hflow w a (0,x)) := by
    rw [hflow, flow_zero]; exact hg
  have hR : (tangentBundle ℝ).SmoothFiberMetricAt ⊤ (fun _ => Gram.std ℝ) 0 := by
    rw [tangentBundle_self]; exact Bundle.smoothFiberMetricWithin_const (.std _)
  simpa only [Moving, Gram.cross_apply, sq_std] using dominates hs (cross_ga hR hm) hg'

end Yamabe.Surgery.ProductGeometry.Shear

end
end OAI

namespace OAI

/-!
# Estimates in the open-seam regime

Fix a transverse interior point x. We work uniformly as z approaches
a seam point at x and as pin width tends to zero (no relation
required between these limits).

* The drift target also approaches x and remains in the regular
  part of the transverse model.
* Smooth motion and angle have bounded derivative near x. This
  controls Hardy costs.
* The slope and weight costs combined from both factors are bounded.
* Even though warp second derivatives grow, the weighted torsion
  is controlled at the pin scale and tends to zero.
-/

noncomputable section

namespace Yamabe.Surgery.ProductGeometry.Shear
open Manifolds Filter Topology
open scoped Yamabe.NormedInstances ContDiff
set_option maxSynthPendingDepth 8

open CollarSystem

variable {e : Seam} {s C L : ℝ} {z : Face}

private abbrev traj (e : Seam) (s : ℝ) := drift Pants.area e.alpha (scaledShear s)
private abbrev N (e : Seam) (s : ℝ) := normal e.alpha s (scaledShear s)
private abbrev transverseCalibration (e : Seam) (s : ℝ) :=
    across Pants.area e.alpha pantsStatic (scaledShear s)

private lemma metric_ga {x : Pants} (hx : 0 < x.boundary) :
    (tangentBundle Pants).SmoothFiberMetricAt ⊤ metric x := by
  constructor
  · have hg := (pantsStatic_regular (0 : ℝ) hx).g
    exact hg.pull (p := Prod.mk 0) (y := x) (smoothAt_const.prodMk smoothAt_id)
  · rw [Set.insert_eq_of_mem (Set.mem_univ _), nhdsWithin_univ]
    filter_upwards [Pants.continuous_boundary.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    exact metric_isGram hy

private lemma panel_regular (hs : 0 < s)
    (hd : SmoothAt ⊤ (traj e s) z) (hx : 0 < (traj e s z).boundary) (r : ℝ) :
    SignedCalibration.RegularAt (fun _ => panel e s) r z := by
  have hn := shows_normal e.smooth_alpha (scaledShear_smooth s) hs r z
  have ht := pantsStatic_regular r hx
  exact hn.regular.pair (ht.pullFamily hd)

private lemma across_rep : (transverseCalibration e s z).Representable :=
  (pantsStatic_rep (traj e s z)).pull _

private lemma across_flat : (transverseCalibration e s z).Flat :=
  (pantsStatic_flat (traj e s z)).pull _

private lemma torsion_bound (hl : 1 ≤ L)
    (hd : DriftBounds Pants.area e.alpha (scaledShear s) z)
    (ha : HasAngularDerivativeBound e.alpha metric L (traj e s z))
    (hf : Warp s C (scaledShear s)) :
    UnitBallBound (panel e s z).metric (s * C * (4*L))
      (torsion e.alpha s (scaledShear s) z) := by
  have hl0 := zero_le_one.trans hl
  have hda : UnitBallBound (panel e s z).metric L (dA e.alpha z) := by
    rw [UnitBallBound.one_iff]
    intro v hv
    have ht : (transverseCalibration e s z).metric v v ≤ 1 :=
      le_trans (le_add_of_nonneg_left ((rep_normal e.alpha s (scaledShear s) z).nonneg v)) hv
    rw [Real.norm_eq_abs]
    apply le_of_sq_le_sq _ hl0
    rw [sq_abs]
    exact (hd.slow ha v).trans ((mul_le_of_le_one_right hl0 ht).trans (le_self_pow₀ hl (by decide)))
  have he : UnitBallBound (panel e s z).metric 1 (frame e.alpha s (scaledShear s) z) :=
    (UnitBallBound.complexGram _).mono_gram fun v =>
      le_add_of_nonneg_right ((across_rep (e := e) (s := s) (z := z)).nonneg v)
  unfold torsion
  apply UnitBallBound.mono
    ((((he.rePart.swedge hda).complex.smul _).add
      ((hda.swedge he).smul _)).smul_complex _)
  rw [Complex.norm_I, one_mul, show ((Nat.choose (1+1) 1 : ℕ) : ℝ) = 2 by norm_num,
    show 4 * L = 2*1*L + 2*L*1 by ring, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (hf.bend _) (by positivity))
    (mul_le_mul_of_nonneg_right (hf.gap _) (by positivity))

private lemma tiny (hl : 1 ≤ L)
    (hd : DriftBounds Pants.area e.alpha (scaledShear s) z)
    (ha : HasAngularDerivativeBound e.alpha metric L (traj e s z))
    (hf : Warp s C (scaledShear s)) {η : ℝ} (he : 3 * (s * C * (4 * L)) ≤ η) :
    ∀ n ∈ (panel e s z).phaseClass, UnitBallBound (panel e s z).metric η n.2 := by
  have hn : ∀ p ∈ (N e s z).phaseClass,
      UnitBallBound (panel e s z).metric (s * C * (4 * L)) p.2 :=
    SurfaceCalibration.testBound_ofFrame (torsion_bound hl hd ha hf) _ _ _
  have ht : ∀ p ∈ (transverseCalibration e s z).phaseClass, UnitBallBound (panel e s z).metric 0 p.2 :=
    fun _ hp => (across_flat _ hp).symm ▸ UnitBallBound.zero
  intro n h
  apply (SurfaceCalibration.testBound_pair (rep_normal ..) across_rep hn ht n h).mono
  simpa only [mul_zero, add_zero] using he

private lemma g_direction (hs : 0 < s) (hs1 : s ≤ 1) {p : ℝ} (hp : |p| ≤ 1) (r : ℝ) :
    (pinchedCollar s p).metric (0,r) (0,r) ≤ 2 * r ^ 2 := by
  rw [pinchedCollar_g hs]
  simpa [sq, mul_assoc] using
    mul_le_mul_of_nonneg_right (sq_gap_bound hs hs1 hp) (sq_nonneg r)

private lemma slope {A B : ℝ}
    (hn : UnitBallBound (pinchedCollar s z.1.1).metric A (pinchedCollar s z.1.1).logDerivative)
    (ht : UnitBallBound (pantsStatic (traj e s z)).metric B (pantsStatic (traj e s z)).logDerivative) :
    UnitBallBound (panel e s z).metric (A+B) (panel e s z).logDerivative :=
  SurfaceCalibration.testBound_l_pair (rep_normal ..) across_rep
    (hn.pull (proj e.alpha (scaledShear s) z)) (ht.pull (diff (traj e s) z))

public lemma panel_ok : ∃ B : ℝ, 1 ≤ B ∧ ∀ e, CollarConditions (panel e) B := by
  obtain ⟨P,hP,pinBound⟩ := pinchedCollar_bounds
  obtain ⟨Q,hQ,dataBound⟩ := pantsStatic_bounds
  obtain ⟨C,_,warp⟩ := rescale_warp ToricCorner.wave_contDiff ToricCorner.wave_hasCompactSupport
  refine ⟨P*Q, one_le_mul_of_one_le_of_one_le hP hQ,
    fun e => ⟨?_, fun {z} _ => band e z⟩⟩

  intro y hy hx η hη
  have hb := (Pants.interior_boundary _).mp hx
  obtain ⟨K,hK,moving⟩ := moving_local darboux e.smooth_alpha
    (Pants.metric_good y.2) (metric_ga hb)
  obtain ⟨L,hL,slow⟩ := angularDerivativeBound_near (e.smooth_alpha y.2) (metric_ga hb)
  obtain ⟨D,hD,hS,hN,hT⟩ : ∃ D : ℝ, 1 ≤ D ∧ P + Q ≤ D ∧
      P + K * C^2 ≤ D ∧ 2 * C^2 * L * K + K ≤ D := by
    simp only [← max_le_iff]; exact ⟨_, le_rfl⟩
  refine ⟨D, hD, ?_⟩

  have hz : Tendsto Prod.snd (regime y) (𝓝 y) := tendsto_snd
  have hz' : Tendsto (fun p => p.2.2) (regime y) (𝓝 y.2) :=
    continuousAt_snd.tendsto.comp hz
  obtain ⟨ht,driftGood⟩ := darboux.limit_drift e.smooth_alpha ToricCorner.wave_contDiff
    ToricCorner.wave_hasCompactSupport scale_limit hz'
  have ht' := tendsto_probe ToricCorner.wave_contDiff.continuous ToricCorner.wave_hasCompactSupport scale_limit hz'
  have mom : Tendsto (fun p => |p.2.1.1|) (regime y) (𝓝 0) := by
    simpa only [hy, abs_zero] using! (continuousAt_fst.fst.tendsto.comp hz).abs
  have eta : Tendsto (fun p => 3 * (p.1 * C * (4*L))) (regime y) (𝓝 0) := by
    simpa only [zero_mul, mul_zero] using
      (((scale_limit (z := y)).mul_const C).mul_const (4*L)).const_mul (3:ℝ)

  filter_upwards [scale_pos, scale_limit.eventually (ge_mem_nhds zero_lt_one),
    mom.eventually (ge_mem_nhds zero_lt_one),
    (Pants.continuous_boundary.continuousAt.tendsto.comp ht).eventually (lt_mem_nhds hb),
    driftGood, ht'.eventually moving, ht.eventually slow,
    eta.eventually (ge_mem_nhds hη)] with ⟨s,z⟩ hs hs1 hp hx hd hm ha hη'

  have hf : Warp s C (scaledShear s) := warp s hs
  obtain ⟨pn,px,pl,pHardy⟩ := pinBound s hs z.1.1
  obtain ⟨qn,qx,ql,-⟩ := dataBound (traj e s z) hx
  have hp0 : 0 ≤ (pinchedCollar s z.1.1).weight :=
    (inv_nonneg.mpr (zero_le_one.trans hP)).trans pn
  have hq : (panel e s z).weight =
      (pinchedCollar s z.1.1).weight * (pantsStatic (traj e s z)).weight := q_patch ..

  constructor
  · exact panel_regular hs hd.sa hx
  · exact area_patch hd (pinchedCollar_area hs) Cyl.area_apply (pantsStatic_area hx)
  · rw [hq, mul_inv]
    exact mul_le_mul pn qn (inv_nonneg.mpr (zero_le_one.trans hQ)) hp0
  · rw [hq]
    exact (mul_le_mul_of_nonneg_left qx hp0).trans
      (mul_le_mul_of_nonneg_right px (zero_le_one.trans hQ))
  · exact (slope pl ql).mono hS
  · exact tiny hL hd ha hf hη'
  · intro v
    exact (hd.hardy_normal hK hm hf hp (g_patch ..) (pHardy hs1 hp) v).trans
      (mul_le_mul_of_nonneg_right hN (sq_nonneg _))
  · intro v
    exact (hd.hardy_transverse hL hm ha hf (g_patch ..) (g_direction hs hs1 hp) v).trans
      (mul_le_mul_of_nonneg_right hT ((Pants.metric_good z.2).isGram.nonneg v))

end Yamabe.Surgery.ProductGeometry.Shear

end
end OAI

namespace OAI

/-!
# Source-side assembly
-/

noncomputable section

namespace Yamabe.Surgery.ProductGeometry.Shear
open Manifolds Filter Topology
open scoped Yamabe.NormedInstances ContDiff
set_option maxSynthPendingDepth 8

open CollarSystem

private lemma diff_turn (e : Seam) (z : Face) :
    diff (fun y : Face => (y.1.1,y.1.2 + e.alpha y.2)) z =
      tilt e.alpha 1 z := by
  apply ContinuousLinearMap.ext
  intro v
  rw [tilt_apply, one_mul]
  have ha : SmoothAt 1 e.alpha z.2 := (e.smooth_alpha _).of_le le_top
  have hb : SmoothAt 1 (Prod.snd ∘ Prod.fst) z := smoothAt_fst.snd
  change diff (fun y : Face => ((Prod.fst ∘ Prod.fst) y,
    (Prod.snd ∘ Prod.fst) y + (e.alpha ∘ Prod.snd) y)) z v = _
  rw [diff_prodMk (smoothAt_fst.comp smoothAt_fst) (hb.add_circle (ha.comp smoothAt_snd)),
    diff_add_circle hb (ha.comp smoothAt_snd), diff_comp smoothAt_fst smoothAt_fst,
    diff_comp smoothAt_snd smoothAt_fst, diff_comp ha smoothAt_snd]
  rw [diff_prod1, diff_prod1, diff_prod2, diff_prod2]
  rfl

private lemma fit (e : Seam) {z : Face} (hz : z.1.1 = 0) {s : ℝ} (hs : 0 < s) :
    panel e s =ᶠ[𝓝 z] SignedCalibration.pullField (shear Pants.area e.alpha) (static s) := by
  have hj : scaledShear s =ᶠ[𝓝 z.1.1] id := hz.symm ▸ scaledShear_in hs
  filter_upwards [continuousAt_fst.fst.eventually hj.eventually_nhds,
    (smoothAt_shear darboux e.smooth_alpha hz).eventually] with y hj hy
  exact patch_inside hj hy (diff_turn e y)

private lemma law_of_alignment (e : Seam) {d s : ℝ} {g : Cyl → Pants}
    {z : Pair} (hs : 0 < s)
    (ha : ∀ᶠ y in 𝓝 z, Alignment Pants.area e.alpha pantsStatic g d s y) :
    ShearLaw (-d) s (SignedCalibration.pullField (collarMap g) (panel e s)) z := by
  have h := ha.self_of_nhds
  refine ⟨h.q, ?_⟩
  have hn := shows_normal e.smooth_alpha (scaledShear_smooth s) hs 0 (collarMap g z)
  have hc : SurfaceCalibration.LocalFrame (fun _ => cuspData) (fun _ => cuspE) (fun _ => cuspA)
      (0 : ℝ) (adjust d s z) := hyper_shows (add_pos_of_pos_of_nonneg
        (pow_pos h.pos _) (sq_nonneg _)) 0
  have law := ((hn.pullFamily h.smoothAt_collarMap).pair (hc.pullFamily (smoothAt_adjust ..))).law
  exact law.congr
    (ha.mono fun _ hy => hy.patch)
    (ha.mono fun _ hy => hy.frameE)
    (ha.mono fun _ hy => hy.frameF)
    (ha.mono fun _ hy => hy.potential)

end Yamabe.Surgery.ProductGeometry.Shear

namespace Yamabe.Surgery.ProductGeometry

open CollarSystem Shear Filter

/-- A cutoff Hamiltonian shear realizes the source conditions with a uniform bound. -/
public theorem CollarSystem.exists_source :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ e, ∃ w, SourceConditions e w B := by
  obtain ⟨B,hB,h⟩ := panel_ok
  refine ⟨B,hB, fun e => ⟨panel e, h e, ?_, ?_⟩⟩
  · intro i z _ h₁ h₂
    filter_upwards [alignment e i h₁ h₂, scale_pos] with p ha hs
    exact law_of_alignment e hs ha
  · intro z _ _
    filter_upwards [scale_pos] with p hs hp
    exact fit e hp hs

end Yamabe.Surgery.ProductGeometry

end
end OAI
