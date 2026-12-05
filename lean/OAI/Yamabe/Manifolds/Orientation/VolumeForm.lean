module

public import OAI.Yamabe.Manifolds.Riemannian.MetricVolume
public import OAI.Yamabe.Manifolds.Orientation.Basic
public import OAI.Yamabe.Fredholm.VolumeForm
public import OAI.Yamabe.Manifolds.Riemannian.SmoothMetric
import OAI.Yamabe.Manifolds.BundleTangentFrame
import OAI.Yamabe.Manifolds.Gram.Basic
import OAI.Yamabe.Manifolds.Alternating.Basic

namespace OAI

/-!
# Volume forms of oriented metrics
-/

public section

set_option maxSynthPendingDepth 8

open Function Filter Set Topology
open Yamabe.Fredholm
open scoped Yamabe.NormedInstances

namespace Yamabe.Manifolds

variable {X E : Type*} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} {k : ℕ∞} {o : Orientation X} {g : Riemannian X} {s : Set X} {x : X}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Q : VectorBundle X V}
  {ω : Form X V n}

namespace Riemannian

theorem volumeForm_pullWithin
    {Y F : Type*} [TopologicalSpace Y] [Space Y] [Model Y F]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (h : Riemannian Y) (hx : Module.finrank ℝ E = n)
    {p : Orientation Y} {f : X → Y} (hp : o.PreservesOrientationOn p f s) :
    EqOn ((h.pullWithin f s).volumeForm o n) (pullFormWithin f s (h.volumeForm p n)) s :=
  fun x hx' => Gram.volForm_pull _ hx (hp x hx')

-- Compose with a map smooth at each image point. At order infinity,
-- ContDiffAt needn't give SmoothAt; check in every finite order.
private theorem compose {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {f : X → A} (g : A → B)
    (hf : SmoothWithin k f s x)
    (hg : ∀ᶠ y in 𝓝[insert x s] x, ContDiffAt ℝ k g (f y)) :
    SmoothWithin k (g ∘ f) s x := by
  rw [smoothWithin_iff]
  filter_upwards [smoothWithin_iff.mp hf, hg, self_mem_nhdsWithin] with y hy hgy hys
  rw [fits_iff_forall_nat]
  intro m hm
  have h : SmoothAt m g (f y) :=
    SmoothAt.of_contDiffAt (hgy.of_le (WithTop.coe_le_coe.mpr hm)) (by simp)
  exact h.fits.comp (hy.of_le hm) (Eventually.of_forall fun _ => trivial) hys

private theorem frame_pos [RegularModel X 1] (ho : o.RegularWithin s x) :
    ∀ᶠ y in 𝓝[insert x s] x,
      LinearOrientation.Pos (o x) (o y) ((tangentBundle X).frame x y).toContinuousLinearMap := by
  apply mem_nhdsWithin_insert.mpr
  constructor
  · simp only [Set.mem_ofPred_eq]
    rw [tangentBundle_frame_self]; exact LinearOrientation.pos_id _
  · filter_upwards [Orientation.regularWithin_iff_frame.mp ho] with y hy
    exact ⟨((tangentBundle X).frame x y).bijective, hy⟩

variable [RegularModel X 1]

theorem SmoothSectionWithin_volumeForm (hx : Module.finrank ℝ E = n)
    (ho : o.RegularWithin s x) (hg : g.SmoothMetricWithin k s x) :
    ((1 : VectorBundle X ℝ).forms n).SmoothSectionWithin k (g.volumeForm o n) s x := by
  -- In frames: pull back by an eventually positive isomorphism.
  let A y := ((tangentBundle X).frame x y).toContinuousLinearMap
  let g' y := (g y).pull (A y)
  have hg' : SmoothWithin k g' s x := hg.1
  unfold Bundle.SmoothSectionWithin
  refine (compose (fun q => Gram.volForm q (o x) n) hg' ?_).congr_of_eventuallyEq_insert ?_
  · filter_upwards [hg.2] with y hy
    exact Gram.contDiffAt_volForm _ hx (hy.pull ((tangentBundle X).frame x y).injective) _
  · filter_upwards [frame_pos ho] with y hy
    exact (Gram.volForm_pull (g y) hx hy).symm

theorem SmoothSectionOn_volumeForm (hx : Module.finrank ℝ E = n)
    (ho : o.RegularOn s) (hg : g.SmoothMetricOn k s) :
    ((1 : VectorBundle X ℝ).forms n).SmoothSectionOn k (g.volumeForm o n) s :=
  fun x hx' => SmoothSectionWithin_volumeForm hx (ho x hx') (hg x hx')

theorem SmoothSection_volumeForm (hx : Module.finrank ℝ E = n)
    (ho : o.Regular) (hg : g.SmoothMetric k) :
    ((1 : VectorBundle X ℝ).forms n).SmoothSection k (g.volumeForm o n) :=
  fun x => SmoothSectionWithin_volumeForm hx (ho x trivial) (hg x)

theorem SmoothSectionWithin_ratio (hx : Module.finrank ℝ E = n)
    (ho : o.RegularWithin s x) (hg : g.SmoothMetricWithin k s x) (hω : (Q.forms n).SmoothSectionWithin k ω s x) :
    Q.SmoothSectionWithin k (g.ratio o ω) s x := by
  let A y := ((tangentBundle X).frame x y).toContinuousLinearMap
  let B y := (Q.frame x y).symm.toContinuousLinearMap
  let g' y := (g y).pull (A y)
  let ω' y := Alternating.map (B y) (Alternating.pull (A y) (ω y))
  have hg' : SmoothWithin k g' s x := hg.1
  have hω' : SmoothWithin k ω' s x := hω
  have him : ∀ᶠ y in 𝓝[insert x s] x, IsGram (g' y) :=
    hg.2.mono fun y hy => hy.pull ((tangentBundle X).frame x y).injective
  unfold Bundle.SmoothSectionWithin
  refine (compose (fun q => Gram.ratio q.1 (o x) q.2)
    (hg'.prodMk hω') ?_).congr_of_eventuallyEq_insert ?_
  · exact him.mono fun _ hy => Gram.contDiffAt_ratio _ hx hy _ _
  · filter_upwards [hg.2, him, frame_pos ho] with y hy hy' hp
    change B y (ratio g o ω y) =
      Gram.ratio (g' y) (o x) (Alternating.map (B y) (Alternating.pull (A y) (ω y)))
    rw [Gram.ratio_map _ hx hy']
    exact congrArg (B y) (Gram.ratio_pull hx hy hp (ω y)).symm

theorem SmoothOn_ratio (hx : Module.finrank ℝ E = n)
    (ho : o.RegularOn s) (hg : g.SmoothMetricOn k s)
    (hω : ((1 : VectorBundle X V).forms n).SmoothSectionOn k ω s) :
    SmoothOn k (g.ratio o ω) s :=
  fun x hx' => SmoothSectionWithin_ratio hx (ho x hx') (hg x hx') (hω x hx')

theorem smooth_ratio (hx : Module.finrank ℝ E = n)
    (ho : o.Regular) (hg : g.SmoothMetric k)
    (hω : ((1 : VectorBundle X V).forms n).SmoothSection k ω) :
    Smooth k (g.ratio o ω) :=
  fun x => SmoothSectionWithin_ratio hx (ho x trivial) (hg x) (hω x)

omit [FiniteDimensional ℝ E] in
private theorem frame_eventually_posAlt {ν : Form X ℝ n}
    (hν : ((1 : VectorBundle X ℝ).forms n).SmoothSectionWithin 0 ν s x) (hp : (o x).PositiveForm (ν x)) :
    ∀ᶠ y in 𝓝[s] x, (o x).PositiveForm (Alternating.pull ((tangentBundle X).frame x y).toContinuousLinearMap (ν y)) := by
  let a y := Alternating.pull ((tangentBundle X).frame x y).toContinuousLinearMap (ν y)
  have hc : SmoothWithin 0 a s x := hν
  have h : (o x).PositiveForm (a x) := by
    dsimp only [a]
    rw [tangentBundle_frame_self]
    exact hp
  exact hc.continuousWithinAt.eventually h.eventually

end Riemannian

namespace Orientation

/-! ### Continuous orientations from a nonvanishing form -/

variable [RegularModel X 1] {ν : Form X ℝ n}

theorem regularOn_of_posAlt (hx : Module.finrank ℝ E = n)
    (hν : ((1 : VectorBundle X ℝ).forms n).SmoothSectionOn 0 ν s)
    (hp : ∀ x ∈ s, (o x).PositiveForm (ν x)) : o.RegularOn s := by
  intro x hxs
  apply regularWithin_iff_frame.mpr
  filter_upwards [Riemannian.frame_eventually_posAlt (hν x hxs) (hp x hxs),
    self_mem_nhdsWithin] with y hy hys
  exact (LinearOrientation.pos_of_positiveForm_pull hx (hp y hys) hy ((tangentBundle X).frame x y).bijective).2

theorem exists_regularOn_of_ne_zero (hx : Module.finrank ℝ E = n)
    (hν : ((1 : VectorBundle X ℝ).forms n).SmoothSectionOn 0 ν s) (hn : ∀ x ∈ s, ν x ≠ 0) :
    ∃ o : Orientation X, o.RegularOn s ∧ ∀ x ∈ s, (o x).PositiveForm (ν x) := by
  let o : Orientation X := fun x => Classical.epsilon fun p => p.PositiveForm (ν x)
  have h : ∀ x ∈ s, (o x).PositiveForm (ν x) :=
    fun x hxs => Classical.epsilon_spec (LinearOrientation.exists_positiveForm hx (hn x hxs))
  exact ⟨o, regularOn_of_posAlt hx hν h, h⟩

theorem RegularWithin.eventually_posAlt (ho : o.RegularWithin s x) (_hx : Module.finrank ℝ E = n)
    (hν : ((1 : VectorBundle X ℝ).forms n).SmoothSectionWithin 0 ν s x) (hp : (o x).PositiveForm (ν x)) :
    ∀ᶠ y in 𝓝[s] x, (o y).PositiveForm (ν y) := by
  filter_upwards [Riemannian.frame_eventually_posAlt hν hp, regularWithin_iff_frame.mp ho] with y hy ho'
  let e := (tangentBundle X).frame x y
  have h : LinearOrientation.Pos (o x) (o y) e.toContinuousLinearMap := ⟨e.bijective, ho'⟩
  have hh : Alternating.pull e.symm.toContinuousLinearMap
      (Alternating.pull ((tangentBundle X).frame x y).toContinuousLinearMap (ν y)) = ν y := by
    ext v
    simp [e, Alternating.pull_apply]
  exact hh ▸ hy.pull h.symm

end Orientation

end Yamabe.Manifolds

end
end OAI
