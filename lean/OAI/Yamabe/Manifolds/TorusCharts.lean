module

public import OAI.Yamabe.Manifolds.Model
public import OAI.Yamabe.Manifolds.TorusQuotient
import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace OAI

/-!
# Circle and torus, instances

The smooth space and model of the real additive circle with period one.
Charts at x are centred representatives of y-x; transition derivatives
are identity.

`UnitAddTorus ι` inherits via Pi instances when `[Fintype ι]`.
-/

open Filter Set Topology

public section
noncomputable section
namespace Yamabe.Manifolds

instance : Space UnitAddCircle where
  ambient := ℝ
  embedding x y := circleLog (y-x)
  continuousAt_embedding x := by
    exact (continuousAt_circleLog (x := x-x) (by simp)).comp
      (f := fun y => y-x) (continuousAt_id.sub continuousAt_const)
  parameters := Unit
  parameter _ := ()
  continuous_parameter := continuous_const

instance : Unparameterized UnitAddCircle where
  leaf _ _ := rfl

instance : Model UnitAddCircle ℝ where
  coord x y := circleLog (y-x)
  fromCoords x _ t := t+x
  mark x y := if ‖y-x‖ < 1/2 then y else x

lemma coord_circle (x y : UnitAddCircle) :
    coord x y = circleLog (y-x) := rfl

lemma inverseCoord_circle (x : UnitAddCircle) (t : ℝ) :
    inverseCoord x t = t+x := rfl

lemma chartSource_circle (x : UnitAddCircle) :
    chartSource x = Metric.ball x (1/2) := by
  ext y
  rw [Metric.mem_ball, dist_eq_norm]
  change ((if ‖y-x‖ < 1/2 then y else x) = y ↔ _)
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by rintro rfl; simp at h) h

private lemma leafTarget_circle_aux (x y : UnitAddCircle) :
    coord x '' (chartSource x ∩ leafSet y) = Metric.ball 0 (1/2) := by
  rw [chartSource_circle]
  apply Subset.antisymm
  · rintro _ ⟨t, ⟨ht, _⟩, rfl⟩
    simpa [coord_circle, Metric.mem_ball, dist_eq_norm] using ht
  · intro t ht
    have hs : |t| < 1/2 := by simpa [Metric.mem_ball] using ht
    refine ⟨t+x, ⟨?_, rfl⟩, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, ← abs_circleLog, circleLog_coe hs]
      exact hs
    · rw [coord_circle, add_sub_cancel_right, circleLog_coe hs]

lemma leafTarget_circle (x : UnitAddCircle) :
    leafTarget x = Metric.ball 0 (1/2) := leafTarget_circle_aux x x

instance : Boundaryless UnitAddCircle where
  inside x := by
    rw [Inside, leafTarget_circle, coord_circle, sub_self, circleLog_zero]
    exact Metric.ball_mem_nhds _ (by norm_num)

variable {n : ℕ∞}

open Space in
private lemma smoothWithin_ctor {X Y : Type*} [TopologicalSpace X] [Space X]
    [TopologicalSpace Y] [Space Y] [Unparameterized Y]
    {f : X → Y} {s : Set X} {x : X}
    (h : ∀ᶠ y in 𝓝 x, ContinuousAt f y ∧
      ∃ g : ambient X → ambient Y, (∀ m : WithTop ℕ∞, ContDiff ℝ m g) ∧
        ∀ᶠ z in 𝓝 y, g (embedding y z) = embedding (f y) (f z)) :
    SmoothWithin n f s x := by
  constructor
  filter_upwards [h.filter_mono nhdsWithin_le_nhds] with y hy
  obtain ⟨hc, g, hg, he⟩ := hy
  refine ⟨hc.continuousWithinAt, ?_, ?_⟩
  · exact ⟨fun _ => parameter (f y), Eventually.of_forall (fun _ => continuousAt_const),
      Eventually.of_forall (fun _ => Unparameterized.leaf _ _)⟩
  · refine fun k _ => ⟨fun _ => g, ?_, he.filter_mono nhdsWithin_le_nhds⟩
    refine Eventually.of_forall fun t => ⟨(hg _).contDiffAt, fun m _ => ?_⟩
    exact (((hg m).continuous_iteratedFDeriv le_rfl).comp continuous_snd).continuousAt

lemma smoothWithin_coord_circle {x y : UnitAddCircle} {s} (h : ‖y-x‖ < 1/2) :
    SmoothWithin n (coord x) s y := by
  apply smoothWithin_ctor
  filter_upwards [((continuous_id.sub continuous_const).norm.continuousAt (x := y)).eventually
    (gt_mem_nhds h)] with z hz
  change ‖z-x‖ < 1/2 at hz
  refine ⟨(continuousAt_circleLog hz).comp (f := fun t => t-x)
    (continuousAt_id.sub continuousAt_const), fun t : ℝ => t + circleLog (z-x), ?_, ?_⟩
  · exact fun _ => contDiff_id.add contDiff_const
  · have hw : ContinuousAt (fun w => ‖w-z‖ + ‖z-x‖) z :=
      ((continuous_id.sub continuous_const).norm.add continuous_const).continuousAt
    filter_upwards [hw.eventually (gt_mem_nhds (a := 1/2) (by simpa using hz))] with w h
    change circleLog (w-z) + circleLog (z-x) = circleLog (w-x)
    rw [← circleLog_add h, sub_add_sub_cancel]

private lemma smoothWithin_chartInverse_circle (x : UnitAddCircle) (s y) :
    SmoothWithin n (chartInverse x) s y := by
  apply smoothWithin_ctor
  refine Eventually.of_forall fun z => ⟨?_, fun w => w.2 - z.2, ?_, ?_⟩
  · exact (((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_snd).add continuous_const).continuousAt
  · exact fun _ => contDiff_snd.sub contDiff_const
  · filter_upwards [continuousAt_snd.eventually (Metric.ball_mem_nhds _ (show 0 < (1 : ℝ)/2 by norm_num))] with w hw
    change w.2 - z.2 = circleLog (w.2+x-(z.2+x))
    rw [add_sub_add_right_eq_sub, ← AddCircle.coe_sub, circleLog_coe (by simpa [Metric.mem_ball, Real.dist_eq] using hw)]

lemma smooth_coe_circle : Smooth n (fun x : ℝ => (x : UnitAddCircle)) := by
  intro x
  apply smoothWithin_ctor
  refine Eventually.of_forall fun y =>
    ⟨(AddCircle.continuous_mk' (1 : ℝ)).continuousAt, fun z => z - y,
      fun _ => contDiff_id.sub contDiff_const, ?_⟩
  filter_upwards [Metric.ball_mem_nhds y (show 0 < (1 : ℝ)/2 by norm_num)] with z hz
  change z - y = circleLog ((z : UnitAddCircle)-y)
  rw [← AddCircle.coe_sub, circleLog_coe (by simpa [Metric.mem_ball, Real.dist_eq] using hz)]

instance : RegularModel UnitAddCircle n where
  mem x := by rw [chartSource_circle]; exact Metric.mem_ball_self (by norm_num)
  isOpen x := by rw [chartSource_circle]; exact Metric.isOpen_ball
  leftInv x := by
    intro y _
    change (circleLog (y-x) : UnitAddCircle) + x = y
    simp
  smoothOn_coord x y hy := smoothWithin_coord_circle (by simpa [chartSource_circle, Metric.mem_ball, dist_eq_norm] using hy)
  smoothOn_chartInverse x y _ := smoothWithin_chartInverse_circle x _ y
  uniqueDiff x y := by rw [leafTarget_circle_aux]; exact Metric.isOpen_ball.uniqueDiffOn
  denseInterior x y := by
    rw [leafTarget_circle_aux, Metric.isOpen_ball.interior_eq]
    exact subset_closure

variable {ι : Type*} [Fintype ι]

lemma coord_torus (x y : UnitAddTorus ι) :
    coord x y = torusLog (y-x) := rfl

lemma inverseCoord_torus (x : UnitAddTorus ι) (t : ι → ℝ) :
    inverseCoord x t = torusQuotient t + x := rfl

lemma chartSource_torus (x : UnitAddTorus ι) :
    chartSource x = Metric.ball x (1/2) := by
  ext y
  rw [Metric.mem_ball, dist_pi_lt_iff (by norm_num), chartSource, mem_ofPred_eq, funext_iff]
  change (∀ i, y i ∈ chartSource (x i)) ↔ _
  simp_rw [chartSource_circle, Metric.mem_ball]

lemma leafTarget_torus (x : UnitAddTorus ι) :
    leafTarget x = Metric.ball 0 (1/2) := by
  rw [leafTarget, chartSource_torus]
  apply Subset.antisymm
  · rintro _ ⟨t, ⟨ht, _⟩, rfl⟩
    simpa [coord_torus, Metric.mem_ball, dist_eq_norm] using ht
  · intro t ht
    have hs : ‖t‖ < 1/2 := by simpa [Metric.mem_ball] using ht
    refine ⟨torusQuotient t + x, ⟨?_, Unparameterized.leaf _ _⟩, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, ← norm_torusLog, torusLog_torusQuotient hs]
      exact hs
    · rw [coord_torus, add_sub_cancel_right, torusLog_torusQuotient hs]

end Yamabe.Manifolds

end

end

end OAI
