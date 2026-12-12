module

public import OAI.Yamabe.TorusCap.DiskBundleTubeData
import OAI.Yamabe.Manifolds.TorusSpectrum
import OAI.Yamabe.Manifolds.FiniteProducts
import OAI.Yamabe.Manifolds.Tube.Differential
import OAI.Yamabe.Manifolds.Smooth.Operations
import OAI.Yamabe.Manifolds.AtlasLocalCharts
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
Smooth polar and cylindrical maps; tube chart properties.

Work with the ambient ℂ × torus, so we have unconstrained polar coordinates.
The marked cylinder coordinates differ by a linear map on angle tuples.
Both parametrizations are local diffeomorphisms for positive radius.
The collar map uses the marked parametrization, reversing radius and restricting
to DiskBundle; uniqueness gives even its one-sided derivative on the boundary.
-/

namespace OAI

noncomputable section
namespace Yamabe.TorusCap.DiskBundleGeometry
open DiskBundle Manifolds Filter Set
open scoped Real Topology

variable {n : ℕ∞}

private lemma localDiffeomorphismAt_val {w : DiskBundle} (hw : Inside w) :
    LocalDiffeomorphismAt n val w := by
  have hn : {z : ℂ | ‖z‖ ≤ 1} ∈ 𝓝 w.1.1 :=
    continuous_norm.continuousAt (Iic_mem_nhds ((inside_iff _).mp hw))
  exact (LocalDiffeomorphismAt.subtype_val (z := w.1) hn).prodMap (LocalDiffeomorphismAt.id (x := w.2))

private lemma continuous_rd : Continuous radius := continuous_fst.norm

private lemma smoothAt_rd {w} (hw : 0 < radius w) : SmoothAt n radius w := by
  have hs : SmoothAt n (fun z : ℂ => ‖z‖) w.1 :=
    .of_contDiffOn (s := {z | z ≠ 0}) (contDiffOn_id.norm ℝ fun _ h => h)
      (isOpen_ne.mem_nhds (norm_pos_iff.mp hw))
  exact hs.comp smoothAt_fst

-- Lift `arg` via principal branch around z (using ratio with z).
private lemma arg_at (z w : ℂ) (hz : z ≠ 0) (hw : w ≠ 0) :
    arg w = ↑(circleLog (arg z) + (w / z).arg / (2 * π)) := by
  apply AddCircle.injective_toCircle one_ne_zero
  apply Subtype.ext
  rw [AddCircle.coe_add, coe_circleLog, AddCircle.toCircle_add, AddCircle.toCircle_apply_mk,
    div_one, mul_div_cancel₀ _ (by positivity), Circle.coe_mul, Circle.coe_exp]
  apply mul_left_cancel₀ (show (↑‖w‖ : ℂ) ≠ 0 by simp [hw])
  rw [norm_mul_toCircle_arg]
  conv_rhs =>
    enter [1]
    rw [← mul_div_cancel₀ ‖w‖ (norm_ne_zero_iff.mpr hz), ← norm_div, Complex.ofReal_mul]
  rw [mul_mul_mul_comm, norm_mul_toCircle_arg, Complex.norm_mul_exp_arg_mul_I,
    mul_div_cancel₀ _ hz]

private lemma smoothAt_arg {z} (hz : z ≠ 0) : SmoothAt n arg z := by
  let s := {w | w / z ∈ Complex.slitPlane}
  have hs : s ∈ 𝓝 z := (continuousAt_id.div_const z)
    (Complex.isOpen_slitPlane.mem_nhds (by simp [hz]))
  have hl : ContDiffOn ℝ (↑n) (fun w => Complex.log (w / z)) s := by
    intro w hw
    exact (((Complex.contDiffAt_log (x := w / z) hw).restrict_scalars ℝ).comp
      (f := fun t => t / z) w (contDiffAt_id.div_const z)).contDiffWithinAt
  have ha : ContDiffOn ℝ (↑n) (fun w => (w / z).arg) s := by
    simp only [← Complex.log_im]
    exact Complex.imCLM.contDiff.comp_contDiffOn hl
  have h : SmoothAt n (fun w => circleLog (arg z) + (w / z).arg / (2 * π)) z :=
    .of_contDiffOn (contDiffOn_const.add (ha.div_const _)) hs
  apply (smooth_coe_circle.comp_smoothAt h).congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hz] with w hw using arg_at z w hz hw

private lemma smooth_polar : Smooth n polar := by
  exact (smooth_fst.smul (smooth_toCircle.comp smooth_snd.fst)).prodMk smooth_snd.snd

private lemma invLocalDiffeomorphismAt_polar {z : ℝ × UnitAddCircle × CoreTorus} (hz : 0 < z.1) :
    LocalInverseAt n polar (fun w => (radius w, arg w.1, w.2)) z where
  smoothAt := smooth_polar.smoothAt
  inv_smoothAt := by
    have hr : 0 < radius (polar z) := by simpa [radius, polar, abs_of_pos hz] using hz
    exact (smoothAt_rd hr).prodMk (((smoothAt_arg (norm_pos_iff.mp hr)).comp smoothAt_fst).prodMk smoothAt_snd)
  left := by
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hz)] with y hy
    simp [radius, polar, abs_of_pos hy, arg_mul_toCircle _ hy]
  right := .of_forall fun w => by simp [polar, radius, norm_mul_toCircle_arg]

private lemma diff_polar (z v) : diff polar z v = polarTan z.1 z.2.1 v := by
  -- First component: derivative of m ∘ q, multiply radius by unit circle point.
  let c (t : UnitAddCircle) := (AddCircle.toCircle t : ℂ)
  let φ (t : ℝ × UnitAddCircle × CoreTorus) := t.2.1
  let q (t : ℝ × UnitAddCircle × CoreTorus) := (t.1, (c ∘ φ) t)
  let m (t : ℝ × ℂ) := t.1 • t.2
  have sc : Smooth 1 c := smooth_toCircle
  have sq : SmoothAt 1 q z := smoothAt_fst.prodMk (sc.comp_smoothAt smoothAt_snd.fst)
  have sm : Smooth 1 m := smooth_fst.smul smooth_snd
  have dm (x h) : diff m x h = x.1 • h.2 + h.1 • x.2 := by
    unfold m
    rw [diff_selfModel,
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).fun_smul
        (hasFDerivAt_snd (𝕜 := ℝ) (p := x))).fderiv]
    rfl
  have dq : diff q z v = (v.1, diff c z.2.1 v.2.1) := by
    have sφ : SmoothAt 1 φ z := smoothAt_snd.fst
    rw [diff_prodMk smoothAt_fst (sc.comp_smoothAt sφ), diff_comp sc.smoothAt sφ]
    unfold φ
    rw [diff_prod1, diff_fst smoothAt_snd, diff_prod2]
    rfl
  change diff (fun t => ((m ∘ q) t, t.2.2)) z v = _
  rw [diff_prodMk (sm.comp_smoothAt sq) smoothAt_snd.snd, diff_snd smoothAt_snd, diff_prod2,
    diff_comp sm.smoothAt sq]
  refine Prod.ext ?_ rfl
  change diff m (q z) (diff q z v) = _
  rw [dm, dq, diff_toCircle]
  simp [q, c, φ, polarTan, Complex.real_smul]
  ring

-- Change of angular parametrization.
private def mark (p : Slope) (z : ℝ × Tor3) : ℝ × UnitAddCircle × CoreTorus :=
  (z.1, -z.2 1, z.2 0 + p.multiplicity • z.2 1, z.2 2 + p.index • z.2 1)

private lemma smooth_mark (p) : Smooth n (mark p) := by
  have h (i : Fin 3) : Smooth n (fun t : ℝ × Tor3 => t.2 i) := smooth_snd.apply i
  have hp (i : Fin 3) (m : ℕ) : Smooth n (fun t : ℝ × Tor3 => t.2 i + m • t.2 1) := by
    simpa using (h i).add_circle ((h 1).zsmul_circle (↑m))
  exact smooth_fst.prodMk ((h 1).neg_circle.prodMk ((hp 0 p.multiplicity).prodMk (hp 2 p.index)))

private lemma diff_mark (p z v) :
    diff (mark p) z v = (v.1, -v.2 1, v.2 0 + p.multiplicity * v.2 1, v.2 2 + p.index * v.2 1) := by
  -- Compute after pullback to universal cover.
  let q (x : ℝ × (Fin 3 → ℝ)) := (x.1, torusQuotient x.2)
  obtain ⟨x, rfl⟩ : ∃ x, q x = z := ⟨(z.1, torusLog z.2), by simp [q]⟩
  have hq : Smooth 1 q := smooth_fst.prodMk (smooth_torusQuotient.comp smooth_snd)
  have dq : diff q x v = v := by
    change diff (fun t => (t.1, (torusQuotient ∘ Prod.snd) t)) x v = _
    rw [diff_prodMk smoothAt_fst (smooth_torusQuotient.comp smooth_snd).smoothAt, diff_comp smooth_torusQuotient.smoothAt smoothAt_snd,
      diff_prod1, diff_prod2, diff_torusQuotient]
    rfl
  rw [show diff (mark p) (q x) v = diff (mark p ∘ q) x v by
    rw [diff_comp (smooth_mark p).smoothAt hq.smoothAt, ContinuousLinearMap.comp_apply, dq]]

  let c (t : ℝ) := (t : UnitAddCircle)
  let L (i : Fin 3) : ℝ × (Fin 3 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj i ∘L .snd ..
  let A := -L 1
  let B := L 0 + (p.multiplicity : ℝ) • L 1
  let C := L 2 + (p.index : ℝ) • L 1
  have heq : mark p ∘ q = fun t => (t.1, (c ∘ A) t, (c ∘ B) t, (c ∘ C) t) := by
    funext t
    simp [mark, q, c, A, B, C, L, torusQuotient_apply, ← nsmul_eq_mul]
  have s (F : ℝ × (Fin 3 → ℝ) →L[ℝ] ℝ) : SmoothAt 1 (c ∘ F) x :=
    smooth_coe_circle.comp_smoothAt (.of_contDiff F.contDiff)
  have d (F : ℝ × (Fin 3 → ℝ) →L[ℝ] ℝ) : diff (c ∘ F) x = F := by
    rw [diff_comp (g := c) smooth_coe_circle.smoothAt (.of_contDiff F.contDiff)]
    dsimp only [c]
    rw [diff_coe_circle, diff_selfModel, F.hasFDerivAt.fderiv]
    rfl
  rw [heq, diff_prodMk smoothAt_fst ((s A).prodMk ((s B).prodMk (s _))),
    diff_prodMk (s A) ((s B).prodMk (s _)), diff_prodMk (s B) (s _),
    d, d, d, diff_prod1]
  rfl

private lemma smooth_cyl (p) : Smooth n (markedPolar p) := smooth_polar.comp (smooth_mark p)

private lemma smoothAt_uncyl (p) {w} (hw : 0 < radius w) : SmoothAt n (uncyl p) w := by
  have ha : SmoothAt n (fun x => arg x.1) w := (smoothAt_arg (norm_pos_iff.mp hw)).comp smoothAt_fst
  have hp (m : ℕ) : SmoothAt n (fun x => m • arg x.1) w := by simpa using ha.zsmul_circle (↑m)
  refine (smoothAt_rd hw).prodMk (smoothAt_pi.mpr fun i => ?_)
  fin_cases i
  · exact smoothAt_snd.fst.add_circle (hp p.multiplicity)
  · exact ha.neg_circle
  · exact smoothAt_snd.snd.add_circle (hp p.index)

private lemma invLocalDiffeomorphismAt_cyl (p) {z : ℝ × Tor3} (hz : 0 < z.1) :
    LocalInverseAt n (markedPolar p) (uncyl p) z where
  smoothAt := (smooth_cyl p).smoothAt
  inv_smoothAt := smoothAt_uncyl p (by simpa [radius_markedPolar, abs_of_pos hz] using hz)
  left := by
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hz)] with y hy using uncyl_markedPolar p hy
  right := .of_forall (markedPolar_uncyl p)

private lemma diff_cyl (p z v) : diff (markedPolar p) z v = markedPolarTan p z v := by
  change diff (polar ∘ mark p) z v = _
  rw [diff_comp smooth_polar.smoothAt (smooth_mark p).smoothAt, ContinuousLinearMap.comp_apply, diff_mark,
    diff_polar]
  rfl

private lemma smoothOn_ann (p) : SmoothOn n (ann p) (Icc 0 1 ×ˢ univ) :=
  smoothOn_iff_val.mpr ((smooth_cyl p).smoothOn.congr fun _ hz => val_ann _ _ hz.1)

private lemma smooth_revR : Smooth n reverseRadius := (smooth_const.sub smooth_fst).prodMk smooth_snd

private lemma invLocalDiffeomorphismAt_revR (z) : LocalInverseAt n reverseRadius reverseRadius z :=
  ⟨smooth_revR.smoothAt, smooth_revR.smoothAt, .of_forall reverseRadius_reverseRadius, .of_forall reverseRadius_reverseRadius⟩

private lemma diff_revR (z v) : diff reverseRadius z v = (-v.1, v.2) := by
  let f := fun r : ℝ => 1 - r
  have hf : Smooth 1 f := smooth_const.sub smooth_id
  change diff (fun t : ℝ × Tor3 => ((f ∘ Prod.fst) t, t.2)) z v = _
  rw [diff_prodMk (hf.comp smooth_fst).smoothAt smoothAt_snd, diff_comp hf.smoothAt smoothAt_fst,
    diff_prod1, diff_prod2, diff_selfModel]
  have hd := ((hasFDerivAt_id (𝕜 := ℝ) z.1).const_sub 1).fderiv
  change fderiv ℝ f z.1 = _ at hd
  rw [hd]
  rfl

private lemma good (p) : (tube p).Regular where
  smoothOn := smoothOn_iff_val.mpr (((smooth_cyl p).comp smooth_revR).smoothOn.congr fun _ hz => val_tube hz)
  smoothOn_inv := by
    intro x hx
    have hr := lt_trans (by norm_num : (0 : ℝ) < 3 / 4) (mem_tube_range.mp hx)
    exact smooth_revR.comp_smoothWithin ((smoothAt_uncyl p hr).comp_smoothWithin smooth_val.smoothWithin)
  sub := subset_univ _
  nhds := by
    intro x hx
    rw [nhdsWithin_univ]
    have hc : Continuous (radius ∘ val) := continuous_rd.comp (smooth_val (n := 0)).continuous
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (mem_tube_range.mp hx))] with y hy
    exact mem_tube_range.mpr hy

private lemma covers (p) : (tube p).Covers := by
  intro x
  rw [inside_iff, mem_tube_seam]
  exact lt_or_eq_of_le (radius_val_mem x).2

private lemma diffWithin_tube {p z} (hz : z ∈ (tube p).domain) (v) :
    diffWithin (tube p) (tube p).domain z v = markedPolarTan p (reverseRadius z) (-v.1, v.2) := by
  have ud := (tube p).uniqueDiffOnLeaves_domain
  rw [← diffWithin_val_comp,
    diffWithin_congr_on (f := val ∘ (tube p)) (g := markedPolar p ∘ reverseRadius) hz
      (fun _ hy => val_tube hy),
    diffWithin_eq_diff hz ud (((smooth_cyl p).comp smooth_revR).smoothAt),
    diff_comp (smooth_cyl p).smoothAt smooth_revR.smoothAt, ContinuousLinearMap.comp_apply, diff_revR, diff_cyl]

private lemma diff_loopA (t v) : diff CoreTorus.loopA t v = (v, 0) := by
  unfold CoreTorus.loopA
  rw [diff_prodMk smooth_coe_circle.smoothAt smoothAt_const, diff_coe_circle, diff_const]
  rfl

private lemma diff_loopB (t v) : diff CoreTorus.loopB t v = (0, v) := by
  unfold CoreTorus.loopB
  rw [diff_prodMk smoothAt_const smooth_coe_circle.smoothAt, diff_coe_circle, diff_const]
  rfl

public theorem _root_.OAI.Yamabe.TorusCap.tube_identities : TubeIdentities :=
  ⟨localDiffeomorphismAt_val, diff_loopA, diff_loopB, continuous_rd, smoothAt_rd, smoothAt_arg, smooth_polar, invLocalDiffeomorphismAt_polar,
    diff_polar, smooth_cyl, smoothAt_uncyl, invLocalDiffeomorphismAt_cyl, diff_cyl, smoothOn_ann, smooth_revR, invLocalDiffeomorphismAt_revR, diff_revR,
    good, covers, diffWithin_tube⟩

end Yamabe.TorusCap.DiskBundleGeometry

end

end OAI
