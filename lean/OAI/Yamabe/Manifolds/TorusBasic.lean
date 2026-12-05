module

public import OAI.Yamabe.Manifolds.TorusCharts
public import OAI.Yamabe.Manifolds.Space.Basic
public import OAI.Yamabe.Manifolds.SpaceLocalDiffeomorphism
import OAI.Yamabe.Manifolds.SmoothVariants
import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace OAI

/-!
# Circle and torus calculus

* `diff_via_circle`, `diff_via_torus`: compute the derivative by pulling back
  via the covering, translated to 0.
* This module uses `@[aos]` to generate some Smooth/SO/SmoothAt variants.
* Smoothness of projection, logarithm off cut, group operations.
-/

open Filter Set Topology

public section
noncomputable section
namespace Yamabe.Manifolds

variable {n : ℕ∞} {ι : Type*} [Fintype ι]

section ChartDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma diff_via_circle (f : UnitAddCircle → E) (x : UnitAddCircle) :
    diff f x = fderiv ℝ (fun v : ℝ => f (v + x)) 0 := by
  rw [diff, diffWithin, coord_circle x x, sub_self, circleLog_zero, fderivWithin_of_mem_nhds]
  · rfl
  rw [leafTargetOn, inter_univ, ← leafTarget, leafTarget_circle]
  exact Metric.ball_mem_nhds _ (by norm_num)

lemma diff_via_torus (f : UnitAddTorus ι → E) (x : UnitAddTorus ι) :
    diff f x = fderiv ℝ (fun v : ι → ℝ => f (torusQuotient v + x)) 0 := by
  rw [diff, diffWithin, coord_torus x x, sub_self, torusLog_zero, fderivWithin_of_mem_nhds]
  · rfl
  rw [leafTargetOn, inter_univ, ← leafTarget, leafTarget_torus]
  exact Metric.ball_mem_nhds _ (by norm_num)

lemma diff_coord_circle {x y : UnitAddCircle} (h : ‖y-x‖ < 1/2) :
    diff (coord x) y = ContinuousLinearMap.id ℝ _ := by
  have he : (fun v : ℝ => coord x (v + y)) =ᶠ[𝓝 0]
      fun v => v + circleLog (y-x) := by
    have hc : ContinuousAt (fun v => ‖v + circleLog (y-x)‖) 0 :=
      (continuous_id.add continuous_const).norm.continuousAt
    filter_upwards [hc.eventually (gt_mem_nhds (a := 1/2) (by simpa using h))] with v hv
    rw [coord_circle, add_sub_assoc]
    exact (by simpa [AddCircle.coe_add] using (circleLog_coe (x := v + circleLog (y-x)) hv))
  refine (diff_via_circle _ _).trans (he.fderiv_eq.trans ?_)
  rw [fderiv_add_const, fderiv_fun_id]

lemma diff_circleLog {x : UnitAddCircle} (h : ‖x‖ < 1/2) :
    diff circleLog x = ContinuousLinearMap.id ℝ _ := by
  have he : circleLog = coord (0 : UnitAddCircle) := by funext; rw [coord_circle, sub_zero]
  rw [he, diff_coord_circle (by simpa using h)]

lemma diff_coord_torus {x y : UnitAddTorus ι} (h : ‖y-x‖ < 1/2) :
    diff (coord x) y = ContinuousLinearMap.id ℝ _ := by
  have he : (fun v : ι → ℝ => coord x (torusQuotient v + y)) =ᶠ[𝓝 0]
      fun v => v + torusLog (y-x) := by
    have hc : ContinuousAt (fun v => ‖v + torusLog (y-x)‖) 0 :=
      (continuous_id.add continuous_const).norm.continuousAt
    filter_upwards [hc.eventually (gt_mem_nhds (a := 1/2) (by simpa using h))] with v hv
    rw [coord_torus, add_sub_assoc]
    exact (by simpa [torusQuotient_add] using (torusLog_torusQuotient (x := v + torusLog (y-x)) hv))
  refine (diff_via_torus _ _).trans (he.fderiv_eq.trans ?_)
  rw [fderiv_add_const, fderiv_fun_id]

lemma diff_torusLog {x : UnitAddTorus ι} (h : ‖x‖ < 1/2) :
    diff torusLog x = ContinuousLinearMap.id ℝ _ := by
  have he : torusLog = coord (0 : UnitAddTorus ι) := by funext; rw [coord_torus, sub_zero]
  rw [he, diff_coord_torus (by simpa using h)]

private lemma diff_from_vector {Y F : Type*} [TopologicalSpace Y] [Space Y] [Model Y F]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → Y) (x : E) :
    diff f x = fderiv ℝ (fun y => coord (f x) (f y)) x := by
  have he : leafTargetOn x univ = univ := by
    refine eq_univ_of_forall fun y => ⟨y, ⟨⟨rfl, Unparameterized.leaf _ _⟩, trivial⟩, rfl⟩
  rw [diff, diffWithin, he, fderivWithin_univ]
  rfl

lemma diff_coe_circle (x : ℝ) :
    diff (fun v : ℝ => (v : UnitAddCircle)) x = ContinuousLinearMap.id ℝ _ := by
  have he : (fun y : ℝ => circleLog ((y : UnitAddCircle) - x)) =ᶠ[𝓝 x] fun y => y - x := by
    filter_upwards [Metric.ball_mem_nhds x (show 0 < (1 : ℝ)/2 by norm_num)] with y hy
    rw [← AddCircle.coe_sub, circleLog_coe (by simpa [Metric.mem_ball, dist_eq_norm] using hy)]
  refine (diff_from_vector _ _).trans (he.fderiv_eq.trans ?_)
  rw [fderiv_sub_const, fderiv_fun_id]

lemma diff_torusQuotient (x : ι → ℝ) :
    diff (torusQuotient (ι := ι)) x = ContinuousLinearMap.id ℝ _ := by
  have he : (fun y : ι → ℝ => torusLog ((torusQuotient y : UnitAddTorus ι) - torusQuotient x)) =ᶠ[𝓝 x] fun y => y - x := by
    filter_upwards [Metric.ball_mem_nhds x (show 0 < (1 : ℝ)/2 by norm_num)] with y hy
    rw [← torusQuotient_sub, torusLog_torusQuotient (by simpa [Metric.mem_ball, dist_eq_norm] using hy)]
  refine (diff_from_vector _ _).trans (he.fderiv_eq.trans ?_)
  rw [fderiv_sub_const, fderiv_fun_id]

lemma diff_at_coe_circle (f : UnitAddCircle → E) (x : ℝ) :
    diff f x = fderiv ℝ (fun y : ℝ => f y) x := by
  rw [diff_via_circle]
  simpa only [AddCircle.coe_add, zero_add] using
    (fderiv_comp_add_right (𝕜 := ℝ) (f := fun y : ℝ => f y) (x := 0) x)

lemma diff_at_torusQuotient (f : UnitAddTorus ι → E) (x : ι → ℝ) :
    diff f (torusQuotient x) = fderiv ℝ (fun y : ι → ℝ => f (torusQuotient y)) x := by
  rw [diff_via_torus]
  simpa only [torusQuotient_add, zero_add] using
    (fderiv_comp_add_right (𝕜 := ℝ) (f := fun y : ι → ℝ => f (torusQuotient y)) (x := 0) x)

end ChartDiff

lemma eventually_diff_coord_circle (x : UnitAddCircle) :
    ∀ᶠ y in 𝓝 x, diff (coord x) y = ContinuousLinearMap.id ℝ _ := by
  filter_upwards [Metric.ball_mem_nhds x (show 0 < (1 : ℝ)/2 by norm_num)] with y hy
  exact diff_coord_circle (by simpa [Metric.mem_ball, dist_eq_norm] using hy)

lemma eventually_diff_coord_torus (x : UnitAddTorus ι) :
    ∀ᶠ y in 𝓝 x, diff (coord x) y = ContinuousLinearMap.id ℝ _ := by
  filter_upwards [Metric.ball_mem_nhds x (show 0 < (1 : ℝ)/2 by norm_num)] with y hy
  exact diff_coord_torus (by simpa [Metric.mem_ball, dist_eq_norm] using hy)

lemma smooth_torusQuotient : Smooth n (torusQuotient (ι := ι)) :=
  smooth_pi.mpr fun i => smooth_coe_circle.comp (smooth_apply i)

lemma smoothAt_coord_circle {x y : UnitAddCircle} (h : ‖y-x‖ < 1/2) : SmoothAt n (coord x) y :=
  smoothWithin_coord_circle h

lemma smoothAt_coord_torus {x y : UnitAddTorus ι} (h : ‖y-x‖ < 1/2) : SmoothAt n (coord x) y :=
  smoothAt_pi.mpr fun i =>
    (smoothAt_coord_circle (x := x i) ((norm_le_pi_norm (y-x) i).trans_lt h)).comp_of_eq (smooth_apply i y) rfl

variable {X : Type*} [TopologicalSpace X] [Space X] {s : Set X} {x : X}

lemma smoothAt_circleLog {y : UnitAddCircle} (h : ‖y‖ < 1/2) : SmoothAt n circleLog y := by
  have he : circleLog = coord (0 : UnitAddCircle) := by funext; rw [coord_circle, sub_zero]
  rw [he]
  exact smoothAt_coord_circle (by simpa using h)

@[jet, aos A]
lemma SmoothWithin.circleLog_comp {f : X → UnitAddCircle} (hf : SmoothWithin n f s x)
    (h : ‖f x‖ < 1/2) :
    SmoothWithin n (fun y => circleLog (f y)) s x :=
  (smoothAt_circleLog h).comp_smoothWithin hf

lemma smoothAt_torusLog {y : UnitAddTorus ι} (h : ‖y‖ < 1/2) : SmoothAt n torusLog y := by
  have he : torusLog = coord (0 : UnitAddTorus ι) := by funext; rw [coord_torus, sub_zero]
  rw [he]
  exact smoothAt_coord_torus (by simpa using h)

@[jet, aos A]
lemma SmoothWithin.torusLog_comp {f : X → UnitAddTorus ι} (hf : SmoothWithin n f s x)
    (h : ‖f x‖ < 1/2) :
    SmoothWithin n (fun y => torusLog (f y)) s x :=
  (smoothAt_torusLog h).comp_smoothWithin hf

@[jet, aos]
lemma SmoothWithin.coe_circle {f : X → ℝ} (hf : SmoothWithin n f s x) :
    SmoothWithin n (fun y => ((f y) : UnitAddCircle)) s x :=
  smooth_coe_circle.comp_smoothWithin hf

lemma localInverseAt_coe_circle (v : ℝ) :
    LocalInverseAt n (fun v : ℝ => (v : UnitAddCircle)) (fun y => coord (v : UnitAddCircle) y + v) v where
  smoothAt := smooth_coe_circle.smoothAt
  inv_smoothAt := (Smooth.of_contDiff (contDiff_id.add contDiff_const)).comp_smoothAt
    (smoothAt_coord_circle (by simp))
  left := by
    filter_upwards [Metric.ball_mem_nhds v (show 0 < (1 : ℝ)/2 by norm_num)] with w hw
    rw [coord_circle, ← AddCircle.coe_sub,
      circleLog_coe (by simpa [Metric.mem_ball, dist_eq_norm] using hw), sub_add_cancel]
  right := Eventually.of_forall fun y => by
    rw [coord_circle, AddCircle.coe_add, coe_circleLog, sub_add_cancel]

lemma localDiffeomorphismAt_coe_circle (v : ℝ) : LocalDiffeomorphismAt n
    (fun v : ℝ => (v : UnitAddCircle)) v :=
  ⟨_, localInverseAt_coe_circle v⟩

@[jet, aos]
lemma SmoothWithin.torusQuotient_comp {f : X → ι → ℝ} (hf : SmoothWithin n f s x) :
    SmoothWithin n (fun y => (torusQuotient (f y) : UnitAddTorus ι)) s x :=
  smooth_torusQuotient.comp_smoothWithin hf

lemma localInverseAt_torusQuotient (v : ι → ℝ) :
    LocalInverseAt n (torusQuotient (ι := ι)) (fun y => coord (torusQuotient v : UnitAddTorus ι) y + v) v where
  smoothAt := smooth_torusQuotient.smoothAt
  inv_smoothAt := (Smooth.of_contDiff (contDiff_id.add contDiff_const)).comp_smoothAt
    (smoothAt_coord_torus (by simp))
  left := by
    filter_upwards [Metric.ball_mem_nhds v (show 0 < (1 : ℝ)/2 by norm_num)] with w hw
    rw [coord_torus, ← torusQuotient_sub,
      torusLog_torusQuotient (by simpa [Metric.mem_ball, dist_eq_norm] using hw), sub_add_cancel]
  right := Eventually.of_forall fun y => by
    rw [coord_torus, torusQuotient_add, torusQuotient_torusLog, sub_add_cancel]

lemma localDiffeomorphismAt_torusQuotient (v : ι → ℝ) : LocalDiffeomorphismAt n
    (torusQuotient (ι := ι)) v :=
  ⟨_, localInverseAt_torusQuotient v⟩

private lemma via_inv {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [Space Y] [Space Z] {p : X → Y} {q : Y → X} (h : LocalInverseAt n p q x) {f : Y → Z} :
    SmoothAt n f (p x) ↔ SmoothAt n (f ∘ p) x := by
  refine ⟨fun hf => hf.comp h.smoothAt, fun hf => ?_⟩
  refine (hf.comp_of_eq h.inv_smoothAt h.left.self_of_nhds).congr_of_eventuallyEq ?_
  filter_upwards [h.right] with y hy
  simp [hy]

lemma smoothAt_via_circle_iff {f : UnitAddCircle → X} (v : ℝ) :
    SmoothAt n f v ↔ SmoothAt n (fun y : ℝ => f y) v :=
  via_inv (localInverseAt_coe_circle v)

lemma smooth_via_circle_iff {f : UnitAddCircle → X} :
    Smooth n f ↔ Smooth n (fun y : ℝ => f y) := by
  refine ⟨fun hf => hf.comp smooth_coe_circle, fun hf y => ?_⟩
  rw [← coe_circleLog y, smoothAt_via_circle_iff]
  exact hf _

lemma smoothAt_via_torus_iff {f : UnitAddTorus ι → X} (v : ι → ℝ) :
    SmoothAt n f (torusQuotient v) ↔ SmoothAt n (fun y : ι → ℝ => f (torusQuotient y)) v :=
  via_inv (localInverseAt_torusQuotient v)

lemma smooth_via_torus_iff {f : UnitAddTorus ι → X} :
    Smooth n f ↔ Smooth n (fun y : ι → ℝ => f (torusQuotient y)) := by
  refine ⟨fun hf => hf.comp smooth_torusQuotient, fun hf y => ?_⟩
  rw [← torusQuotient_torusLog y, smoothAt_via_torus_iff]
  exact hf _

/-- Global lift smooth near one point (not assumed smooth elsewhere). -/
@[aos A]
lemma SmoothWithin.lift_circle {f : X → UnitAddCircle} (hf : SmoothWithin n f s x) :
    ∃ g : X → ℝ, SmoothWithin n g s x ∧ f = (fun y => ((g y) : UnitAddCircle)) := by
  refine ⟨fun y => coord (f x) (f y) + circleLog (f x), ?_, ?_⟩
  · exact (Smooth.of_contDiff (contDiff_id.add contDiff_const)).comp_smoothWithin
      ((smoothAt_coord_circle (by simp)).comp_smoothWithin hf)
  · funext y
    dsimp only
    rw [coord_circle, AddCircle.coe_add, coe_circleLog, coe_circleLog, sub_add_cancel]

@[jet, aos]
lemma SmoothWithin.add_circle {f g : X → UnitAddCircle} (hf : SmoothWithin n f s x)
    (hg : SmoothWithin n g s x) :
    SmoothWithin n (fun y => f y + g y) s x := by
  obtain ⟨f, hf', rfl⟩ := hf.lift_circle
  obtain ⟨g, hg', rfl⟩ := hg.lift_circle
  simp_rw [← AddCircle.coe_add]
  exact ((Smooth.of_contDiff (contDiff_fst.add contDiff_snd)).comp_smoothWithin (hf'.prodMk hg')).coe_circle

@[jet, aos]
lemma SmoothWithin.neg_circle {f : X → UnitAddCircle} (hf : SmoothWithin n f s x) :
    SmoothWithin n (fun y => -f y) s x := by
  obtain ⟨f, hf', rfl⟩ := hf.lift_circle
  simp_rw [← AddCircle.coe_neg]
  exact ((Smooth.of_contDiff contDiff_id.neg).comp_smoothWithin hf').coe_circle

/-- Global lift smooth near one point (not assumed smooth elsewhere). -/
@[aos A]
lemma SmoothWithin.lift_torus {f : X → UnitAddTorus ι} (hf : SmoothWithin n f s x) :
    ∃ g : X → ι → ℝ, SmoothWithin n g s x ∧ f = (fun y => (torusQuotient (g y) : UnitAddTorus ι)) := by
  refine ⟨fun y => coord (f x) (f y) + torusLog (f x), ?_, ?_⟩
  · exact (Smooth.of_contDiff (contDiff_id.add contDiff_const)).comp_smoothWithin
      ((smoothAt_coord_torus (by simp)).comp_smoothWithin hf)
  · funext y
    dsimp only
    rw [coord_torus, torusQuotient_add, torusQuotient_torusLog, torusQuotient_torusLog, sub_add_cancel]

@[jet, aos]
lemma SmoothWithin.add_torus {f g : X → UnitAddTorus ι} (hf : SmoothWithin n f s x)
    (hg : SmoothWithin n g s x) :
    SmoothWithin n (fun y => f y + g y) s x := by
  obtain ⟨f, hf', rfl⟩ := hf.lift_torus
  obtain ⟨g, hg', rfl⟩ := hg.lift_torus
  simp_rw [← torusQuotient_add]
  exact ((Smooth.of_contDiff (contDiff_fst.add contDiff_snd)).comp_smoothWithin (hf'.prodMk hg')).torusQuotient_comp

@[jet, aos]
lemma SmoothWithin.neg_torus {f : X → UnitAddTorus ι} (hf : SmoothWithin n f s x) :
    SmoothWithin n (fun y => -f y) s x := by
  obtain ⟨f, hf', rfl⟩ := hf.lift_torus
  simp_rw [← torusQuotient_neg]
  exact ((Smooth.of_contDiff contDiff_id.neg).comp_smoothWithin hf').torusQuotient_comp

@[jet, aos]
lemma SmoothWithin.sub_circle {f g : X → UnitAddCircle} (hf : SmoothWithin n f s x)
    (hg : SmoothWithin n g s x) :
    SmoothWithin n (fun y => f y - g y) s x := by
  simp_rw [sub_eq_add_neg]
  exact hf.add_circle hg.neg_circle

@[jet, aos]
lemma SmoothWithin.zsmul_circle {f : X → UnitAddCircle} (hf : SmoothWithin n f s x) (z : ℤ) :
    SmoothWithin n (fun y => z • f y) s x := by
  obtain ⟨f, hf', rfl⟩ := hf.lift_circle
  simp_rw [← AddCircle.coe_zsmul]
  exact ((Smooth.of_contDiff (contDiff_id.const_smul z)).comp_smoothWithin hf').coe_circle

@[jet, aos A]
lemma SmoothWithin.sum_circle {α : Type*} (t : Finset α) {f : α → X → UnitAddCircle}
    (hf : ∀ i ∈ t, SmoothWithin n (f i) s x) : SmoothWithin n (fun y => ∑ i ∈ t, f i y) s x := by
  classical
  induction t using Finset.induction with
  | empty => simpa using smoothWithin_const
  | @insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (by simp)).add_circle (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

@[jet, aos]
lemma SmoothWithin.sub_torus {f g : X → UnitAddTorus ι} (hf : SmoothWithin n f s x)
    (hg : SmoothWithin n g s x) :
    SmoothWithin n (fun y => f y - g y) s x := by
  simp_rw [sub_eq_add_neg]
  exact hf.add_torus hg.neg_torus

@[jet, aos]
lemma SmoothWithin.zsmul_torus {f : X → UnitAddTorus ι} (hf : SmoothWithin n f s x) (z : ℤ) :
    SmoothWithin n (fun y => z • f y) s x := by
  obtain ⟨f, hf', rfl⟩ := hf.lift_torus
  simp_rw [← torusQuotient_zsmul]
  exact ((Smooth.of_contDiff (contDiff_id.const_smul z)).comp_smoothWithin hf').torusQuotient_comp

@[jet, aos A]
lemma SmoothWithin.sum_torus {α : Type*} (t : Finset α) {f : α → X → UnitAddTorus ι}
    (hf : ∀ i ∈ t, SmoothWithin n (f i) s x) : SmoothWithin n (fun y => ∑ i ∈ t, f i y) s x := by
  classical
  induction t using Finset.induction with
  | empty => simpa using smoothWithin_const
  | @insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (by simp)).add_torus (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma localInverseAt_circleLog {x : UnitAddCircle} (h : ‖x‖ < 1/2) :
    LocalInverseAt n circleLog (fun v : ℝ => (v : UnitAddCircle)) x where
  smoothAt := smoothAt_circleLog h
  inv_smoothAt := smooth_coe_circle.smoothAt
  left := Eventually.of_forall coe_circleLog
  right := by
    filter_upwards [continuous_norm.continuousAt.eventually
      (gt_mem_nhds (show ‖circleLog x‖ < 1/2 by simpa using h))] with y hy
    exact circleLog_coe hy

lemma localInverseAt_coe_circle_circleLog {x : ℝ} (h : ‖x‖ < 1/2) :
    LocalInverseAt n (fun v : ℝ => (v : UnitAddCircle)) circleLog x where
  smoothAt := smooth_coe_circle.smoothAt
  inv_smoothAt := smoothAt_circleLog (by rw [← abs_circleLog, circleLog_coe h]; exact h)
  left := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds h)] with y hy
    exact circleLog_coe hy
  right := Eventually.of_forall coe_circleLog

lemma localInverseAt_torusLog {x : UnitAddTorus ι} (h : ‖x‖ < 1/2) :
    LocalInverseAt n torusLog (torusQuotient (ι := ι)) x where
  smoothAt := smoothAt_torusLog h
  inv_smoothAt := smooth_torusQuotient.smoothAt
  left := Eventually.of_forall torusQuotient_torusLog
  right := by
    filter_upwards [continuous_norm.continuousAt.eventually
      (gt_mem_nhds (show ‖torusLog x‖ < 1/2 by simpa using h))] with y hy
    exact torusLog_torusQuotient hy

lemma localInverseAt_torusQuotient_torusLog {x : ι → ℝ} (h : ‖x‖ < 1/2) :
    LocalInverseAt n (torusQuotient (ι := ι)) torusLog x where
  smoothAt := smooth_torusQuotient.smoothAt
  inv_smoothAt := smoothAt_torusLog (by rw [← norm_torusLog, torusLog_torusQuotient h]; exact h)
  left := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds h)] with y hy
    exact torusLog_torusQuotient hy
  right := Eventually.of_forall torusQuotient_torusLog

end Yamabe.Manifolds

end

end

end OAI
