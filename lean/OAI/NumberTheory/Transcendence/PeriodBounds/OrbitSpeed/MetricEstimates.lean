module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.OrbitGerm
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.PullbackTensor

/-!
# The metric part

* `Wheel.momentum`: pull a metric differential across the local multiplication.
* `Probe.quad`: compute it on tests.
* `pace_sq`: metric differential to path speed.
* `Wheel.gradient`: derivative of local multiplication.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Vec
open Filter MeasureTheory SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel CAT
open scoped Topology NNReal
open Set
universe u v
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type v} [MetricSpace X]

lemma rollback {i : X → X} (hi : Isometry i) {f : E → X} {s : E → ℝ}
    {x : E} (h : HasMDAt (i ∘ f) s x) : HasMDAt f s x :=
  h.congr_of_dist (.of_forall fun _ => (hi.dist_eq ..).symm)

variable {B : Form X} {a : E} {f : E → X}

lemma Wheel.momentum [FiniteDimensional ℝ E] [Space X]
    (W : Wheel B a f) :
    ∃ p : E →L[ℝ] E →L[ℝ] ℝ, (∀ x y, p x y = p y x) ∧ HasQAt f (fun v => p v v) a := by
  obtain ⟨K, s, hs, lip⟩ := W.lip
  have hd : ∀ᶠ x in 𝓝 a, DifferentiableAt ℝ (fun y => W.join (x, y)) a := by
    filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually
      (W.smooth.eventually (by simp))] with x hx
    exact (hx.differentiableAt one_ne_zero).comp a (f := fun y => (x, y))
      (differentiableAt_const x |>.prodMk differentiableAt_id)
  have acts := W.acts
  rw [nhds_prod_eq] at acts
  borelize E
  let μ : Measure E := Measure.addHaar
  obtain ⟨s', sub, ho, h⟩ := mem_nhds_iff.mp ((eventually_mem_set.mpr hs).and
    (hd.and (acts.curry.and (W.unit.and W.iso))))
  have := ae_restrict_neBot.mpr (ho.measure_pos μ ⟨_, h⟩).ne'
  have lip' : LocallyLipschitzOn s' f := fun _ _ =>
    ⟨_, _, self_mem_nhdsWithin, lip.mono fun _ h' => (sub h').1⟩
  obtain ⟨x, hx, p, md⟩ := ((ae_restrict_mem ho.measurableSet).and
    (ae_exists_hasMDAt (μ := μ) (by rw [ho.interior_eq]) lip')).exists
  obtain ⟨_, hd, acts, ⟨_, unit⟩, iso, _⟩ := sub hx
  let g y := W.join (x, y)
  have ug : g a = x := unit
  rw [← ug] at md
  have back : HasMDAt f (fun v => p (fderiv ℝ g a v)) a :=
    rollback iso ((md.comp_hasFDerivAt hd.hasFDerivAt).congr (EventuallyEq.symm acts))
  obtain ⟨q, hq⟩ := back.quadratic
  let b := (LinearMap.toContinuousLinearMap.toLinearMap.comp
    (QuadraticMap.associated q)).toContinuousLinearMap
  have hb (v) : b v v = (p (fderiv ℝ g a v)) ^ 2 :=
    (QuadraticMap.associated_eq_self_apply ℝ q v).trans (hq _).symm
  exact ⟨b, QuadraticMap.associated_isSymm ℝ q,
    back.hasQAt.congr_q (fun v => (hb v).symm)⟩

structure Probe (B : Form X) (a : E) (f : E → X) (g : ℂ → X)
    (z : ℂ) (L : ℂ →L[ℝ] E) where
  i : X → X
  c : ℂ → E
  iso : Isometry i
  moves : B.MapsTo B i
  here : c z = a
  diff : HasStrictFDerivAt c L z
  matchAt : i ∘ g =ᶠ[𝓝 z] f ∘ c

namespace Probe
variable {g : ℂ → X} {z : ℂ} {L : ℂ →L[ℝ] E}
  (P : Probe B a f g z L)

include P

lemma lip (W : Wheel B a f) :
    ∃ K, ∃ s ∈ 𝓝 z, LipschitzOnWith K g s := by
  obtain ⟨K, s, hs, h⟩ := W.lip
  obtain ⟨C, t, ht, d⟩ := P.diff.exists_lipschitzOnWith
  rw [← P.here] at hs
  have near := ((eventually_mem_set.mpr ht).and
    ((eventually_mem_set.mpr (P.diff.continuousAt.preimage_mem_nhds hs)).and P.matchAt))
  refine ⟨K * C, _, near, fun x hx y hy => ?_⟩
  rw [← P.iso.edist_eq]
  change edist ((P.i ∘ g) _) ((P.i ∘ g) _) ≤ _
  rw [hx.2.2, hy.2.2, ENNReal.coe_mul, mul_assoc]
  exact (h hx.2.1 hy.2.1).trans (mul_le_mul_right (d hx.1 hy.1) _)

lemma metric {q : E → ℝ} (h : HasQAt f q a) :
    HasQAt g (fun v => q (L v)) z :=
  ⟨fun _ => h.1 _, rollback P.iso (by
    rw [← P.here] at h
    exact ((h.comp_hasFDerivAt P.diff.hasFDerivAt).congr P.matchAt).2)⟩

lemma quad [Space X] {q : E → ℝ} (h : HasQAt f q a) (v : ℂ) :
    quad (qField g z) v = q (L v) :=
  congrFun ((P.metric h).2.hasQAt_qField.unique (P.metric h)) v

end Probe

lemma pace_sq {p : E →L[ℝ] E →L[ℝ] ℝ} (h : HasQAt f (fun v => p v v) a)
    (c : ℝ → E) (v : E) (hc : HasDerivAt c v 0) (h0 : c 0 = a) :
    Tendsto (fun t => dist (f (c t)) (f a) ^ 2 / t ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (p v v)) := by
  rw [← h0] at h ⊢
  have both := (h.comp_hasFDerivAt hc.hasFDerivAt).speed_sq
  rw [← nhdsLT_sup_nhdsGT, tendsto_sup]
  constructor
  · have lim := (both (-1)).comp tendsto_neg_nhdsLT_neg
    simpa [Function.comp_def, div_pow] using lim
  · simpa [div_pow] using both 1

lemma Wheel.gradient (W : Wheel B a f) (v w : E) :
    fderiv ℝ W.join (a, a) (v, w) = v + w := by
  have d := (W.smooth.differentiableAt one_ne_zero).hasFDerivAt
  have L := d.comp a (f := fun x => (x, a))
    ((hasFDerivAt_id _).prodMk (hasFDerivAt_const ..))
  have R := d.comp a (f := fun y => (a, y))
    ((hasFDerivAt_const ..).prodMk (hasFDerivAt_id _))
  have A := L.unique ((hasFDerivAt_id (𝕜 := ℝ) a).congr_of_eventuallyEq (eventually_and.mp W.unit).2)
  have C := R.unique ((hasFDerivAt_id (𝕜 := ℝ) a).congr_of_eventuallyEq (eventually_and.mp W.unit).1)
  rw [show (v, w) = (v, 0) + (0, w) by ext <;> simp, map_add]
  exact congrArg₂ _ (DFunLike.congr_fun A v) (DFunLike.congr_fun C w)

end OAI.NumberTheory.Transcendence.PeriodBounds.Vec
