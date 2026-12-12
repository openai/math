module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus.Beltrami
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.PointwiseEnergy
import Mathlib.MeasureTheory.Function.Jacobian
import OAI.NumberTheory.Transcendence.Arcs.Surface.Riemann
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Sobolev transfer and removability through the seams

Homeomorphism of opens, smooth oriented bounded distortion on a good
conull open (SeamRemoval); RegularOffNull if the image good set too is conull in target.
Transfer of Rough uses the change of variables theorem on good.
If bad is contained in finitely many lines and we have RegularOffNull,
then despite not knowing much structure of the bad set's image, we
can get Fine on target via Stokes (`wedge`) on source, and
deduce removability as well as transfer for Lipschitz scalar fields.

Then build such coordinates for frames, using the solvent, ratio bounds
and a normal families argument (see `mill` and `BoundedDistortionField.layer`).

Compare Plane integration/energy results e.g. Arcs.Surface.Riemann
and Arcs.Surface.Hodge.Energy; SurfaceMetric.Paint; also Triangulation.Transfer
and pointers there. Reusing MetricVelocity.Point's Dirichlet energy calculus.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus

open Set Filter MeasureTheory Topology

open MetricMesh
open scoped ContDiff
open Complex

abbrev Gate := OpenPartialHomeomorph ℂ ℂ

variable {e : Gate} {U s : Set ℂ} {K : ℝ} {x : ℂ}

/-- As in Signed.symm of Triangulation.Transfer; here retaining derivative. -/
lemma regular_inv (hx : x ∈ e.source) (hc : ContDiffAt ℝ ∞ e x)
    (hd : (fderiv ℝ e x).det ≠ 0) :
    ContDiffAt ℝ ∞ e.symm (e x) ∧
    fderiv ℝ e.symm (e x) = (fderiv ℝ e x).inverse := by
  let L := (fderiv ℝ e x).toContinuousLinearEquivOfDetNeZero hd
  have hf : HasFDerivAt e (L : Op) (e.symm (e x)) := by
    rw [e.left_inv hx]
    exact (hc.differentiableAt (by simp)).hasFDerivAt
  exact ⟨e.contDiffAt_symm (e.map_source hx) hf (by rwa [e.left_inv hx]),
    (e.hasFDerivAt_symm (e.map_source hx) hf).fderiv.trans
      (ContinuousLinearMap.inverse_equiv L).symm⟩

structure SeamRemoval (K : ℝ) (e : Gate) (U : Set ℂ) : Prop where
  one : 1 ≤ K
  op : IsOpen U
  sub : U ⊆ e.source
  full : U =ᵐ[volume] e.source
  smooth {x : ℂ} : x ∈ U → ContDiffAt ℝ ∞ e x
  warm {x : ℂ} : x ∈ U → Warm K (fderiv ℝ e x)

structure RegularOffNull (K : ℝ) (e : Gate) (U : Set ℂ) : Prop extends SeamRemoval K e U where
  full' : e '' U =ᵐ[volume] e.target

namespace SeamRemoval
variable (h : SeamRemoval K e U)
include h

lemma img : e '' U ⊆ e.target := (e.mapsTo.mono_left h.sub).image_subset

lemma op_img : IsOpen (e '' U) := e.isOpen_image_of_subset_source h.op h.sub

lemma ae : ∀ᵐ x ∂volume.restrict e.source, x ∈ U := by
  rw [Measure.restrict_congr_set h.full.symm]
  exact ae_restrict_mem h.op.measurableSet

lemma diff (hx : x ∈ U) : DifferentiableAt ℝ e x :=
  (h.smooth hx).differentiableAt (by simp)

lemma reg (hx : x ∈ U) :
    ContDiffAt ℝ ∞ e.symm (e x) ∧ fderiv ℝ e.symm (e x) = (fderiv ℝ e x).inverse :=
  regular_inv (h.sub hx) (h.smooth hx) (h.warm hx).pos.ne'

lemma inter_full (hs : s ⊆ e.source) : (s ∩ U : Set ℂ) =ᵐ[volume] s := by
  simpa only [inter_eq_self_of_subset_left hs] using
    EventuallyEqSet.inter (EventuallyEqSet.refl _ s) h.full

lemma null (hs : s ⊆ e.source) (hz : volume (e '' s) = 0) : volume s = 0 := by
  rw [← measure_congr (h.inter_full hs)]
  have hn : volume (e '' (s ∩ U)) = 0 :=
    measure_mono_null (image_mono inter_subset_left) hz
  rw [← (e.leftInvOn.mono (inter_subset_left.trans hs)).image_image]
  refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _ ?_ hn
  rintro _ ⟨y, hy, rfl⟩
  exact ((h.reg hy.2).1.differentiableAt (by simp)).differentiableWithinAt

lemma pull {P : ℂ → Prop} (hp : ∀ᵐ y ∂volume.restrict e.target, P y) :
    ∀ᵐ x ∂volume.restrict e.source, P (e x) := by
  rw [ae_iff, Measure.restrict_apply' e.open_target.measurableSet] at hp
  rw [ae_iff, Measure.restrict_apply' e.open_source.measurableSet]
  refine h.null inter_subset_right (measure_mono_null ?_ hp)
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨hx.1, e.map_source hx.2⟩

end SeamRemoval

@[expose] def carry (e : Gate) (f : ℂ → ℝ) (x : ℂ) : ℝ :=
  |(fderiv ℝ e x).det| * f (e x)

variable {u : ℂ → ℝ}

namespace SeamRemoval
variable (h : SeamRemoval K e U)
include h

lemma within (hs : s ⊆ U) :
    ∀ x ∈ s, HasFDerivWithinAt e (fderiv ℝ e x) s x :=
  fun _ hx => (h.diff (hs hx)).hasFDerivAt.hasFDerivWithinAt

lemma carry_integrable (hs : MeasurableSet s) (sub : s ⊆ e.source)
    (hi : IntegrableOn u (e '' s)) :
    IntegrableOn (carry e u) s := by
  rw [IntegrableOn, ← Measure.restrict_congr_set (h.inter_full sub)]
  exact (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    (hs.inter h.op.measurableSet) (h.within inter_subset_right)
    (e.injOn.mono (inter_subset_left.trans sub)) u).mp
    (hi.mono_set (image_mono inter_subset_left))

lemma comp_diff (hu : Rough u e.target) :
    ∀ᵐ x ∂volume.restrict e.source, DifferentiableAt ℝ (u ∘ e) x := by
  filter_upwards [h.ae, h.pull hu.diff] with x hx hx' using hx'.comp x (h.diff hx)

lemma comp_le (hu : Rough u e.target) :
    ∀ᵐ x ∂volume.restrict e.source, ink (u ∘ e) x ≤ K * carry e (ink u) x := by
  filter_upwards [h.ae, h.pull hu.diff] with x hx hx'
  unfold carry ink
  rw [fderiv_comp x hx' (h.diff hx)]
  calc
    _ ≤ (‖fderiv ℝ u (e x)‖ * ‖fderiv ℝ e x‖)^2 := by
      gcongr
      exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ _ := by
      rw [mul_pow, ← mul_assoc K, mul_comm (K * _)]
      exact mul_le_mul_of_nonneg_left (h.warm hx).stretch.le (sq_nonneg _)

lemma comp_integrable (hu : Rough u e.target)
    (hs : MeasurableSet s) (sub : s ⊆ e.source) (hi : IntegrableOn (ink u) (e '' s)) :
    IntegrableOn (ink (u ∘ e)) s := by
  apply ((h.carry_integrable hs sub hi).integrable.const_mul K).mono'
    (((measurable_fderiv ℝ _).norm.pow_const 2).aestronglyMeasurable)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset sub (h.comp_le hu)] with x hx
  rwa [Real.norm_of_nonneg (sq_nonneg _)]

lemma comp (hu : Rough u e.target) : Rough (u ∘ e) e.source := by
  refine ⟨hu.cont.comp e.continuousOn e.mapsTo, h.comp_diff hu,
    (locallyIntegrableOn_iff e.open_source.isLocallyClosed).mpr fun t sub ht => ?_⟩
  exact h.comp_integrable hu ht.measurableSet sub (hu.sq.integrableOn_compact_subset
    ((e.mapsTo.mono_left sub).image_subset) (ht.image_of_continuousOn (e.continuousOn.mono sub)))

lemma lip (hx : x ∈ U) : LipAt (⇑e) x :=
  LipAt.smooth ((h.smooth hx).of_le (by simp))

end SeamRemoval

namespace RegularOffNull
variable (h : RegularOffNull K e U)
include h

lemma symm : RegularOffNull K e.symm (e '' U) where
  one := h.one
  op := h.op_img
  sub := h.img
  full := h.full'
  smooth := by
    rintro _ ⟨x, hx, rfl⟩
    exact (h.reg hx).1
  warm := by
    rintro _ ⟨x, hx, rfl⟩
    rw [(h.reg hx).2]
    exact (h.warm hx).inv
  full' := by
    rw [(e.leftInvOn.mono h.sub).image_image]
    exact h.full

lemma null_iff (hs : s ⊆ e.source) : volume (e '' s) = 0 ↔ volume s = 0 :=
  ⟨h.null hs, fun hz => h.symm.null (e.mapsTo.mono_left hs).image_subset
    (by rwa [(e.leftInvOn.mono hs).image_image])⟩

lemma integral (u : ℂ → ℝ) :
    (∫ y in e.target, u y) = ∫ x in e.source, carry e u x := by
  rw [← setIntegral_congr_set h.full, ← setIntegral_congr_set h.full']
  exact integral_image_eq_integral_abs_det_fderiv_smul volume h.op.measurableSet
    (h.within subset_rfl) (e.injOn.mono h.sub) u

lemma lintegral (u : ℂ → ℝ) :
    (∫⁻ y in e.target, ENNReal.ofReal (u y)) =
      ∫⁻ x in e.source, ENNReal.ofReal (carry e u x) := by
  simp_rw [carry, ENNReal.ofReal_mul (abs_nonneg _)]
  rw [← setLIntegral_congr h.full, ← setLIntegral_congr h.full']
  exact lintegral_image_eq_lintegral_abs_det_fderiv_mul volume h.op.measurableSet
    (h.within subset_rfl) (e.injOn.mono h.sub) _

lemma comp_bound (hu : Rough u e.target) (hi : IntegrableOn (ink u) e.target) :
    IntegrableOn (ink (u ∘ e)) e.source ∧
    (∫ x in e.source, ink (u ∘ e) x) ≤ K * ∫ y in e.target, ink u y := by
  rw [← e.image_source_eq_target] at hi
  have H := h.comp_integrable hu e.open_source.measurableSet subset_rfl hi
  rw [h.integral, ← integral_const_mul]
  exact ⟨H, integral_mono_ae H
    ((h.carry_integrable e.open_source.measurableSet subset_rfl hi).integrable.const_mul K)
    (h.comp_le hu)⟩

end RegularOffNull

lemma SeamRemoval.silky (h : SeamRemoval K e e.source) : RegularOffNull K e e.source :=
  ⟨h, by rw [e.image_source_eq_target]⟩

lemma SeamRemoval.symm (h : SeamRemoval K e e.source) : SeamRemoval K e.symm e.symm.source := by
  have H := h.silky.symm.toSeamRemoval
  rwa [e.image_source_eq_target] at H

lemma SeamRemoval.shrinks {φ : ℂ ≃ₜ ℂ} (h : SeamRemoval K φ.toOpenPartialHomeomorph univ) :
    Shrinks K φ := by
  intro f hf hk
  have hu := Rough.smooth isOpen_univ ((hf.of_le (by simp)).contDiffOn)
  refine ⟨fun x => (LipAt.smooth ((hf.of_le (by simp)).contDiffAt)).comp
    (h.lip (mem_univ x)), ?_⟩
  simpa [inkpot] using h.silky.comp_bound hu (ink_integrable hf hk).integrableOn

lemma SeamRemoval.holo (op : IsOpen U) (sub : U ⊆ e.source)
    (full : U =ᵐ[volume] e.source)
    (h : ∀ z ∈ U, AnalyticAt ℂ e z) : SeamRemoval 1 e U where
  one := le_rfl
  op := op
  sub := sub
  full := full
  smooth hz := (h _ hz).contDiffAt.restrict_scalars ℝ
  warm hz := Warm.one.of_tint (tint_holo (h _ hz).differentiableAt
    (Arcs.Surface.Riemann.deriv_ne (sub hz) (h _ hz)))

-- det_two is also the last couple of tactic lines of energy_dq.
private lemma wedge_id (L : ℂ →L[ℝ] ℝ) (A : Op) (a : ℂ) :
    A.det * L a =
      L (A 1) * innerSL ℝ (I * a) (A I) - L (A I) * innerSL ℝ (I * a) (A 1) := by
  rw [mul_comm (L (A 1)), mul_comm (L (A I))]
  simp only [← smul_eq_mul, ← map_smul L, ← map_sub]
  congr 1
  rw [det_two]
  apply Complex.ext <;> simp [Complex.inner] <;> ring

/-- To verify Fine on target, it suffices to verify it on source for
pullbacks of coordinates and cutoffs of the given function. -/
lemma RegularOffNull.fine (h : RegularOffNull K e U) (hu : Rough u e.target)
    (coord : ∀ L : ℂ →L[ℝ] ℝ, Fine (L ∘ e) e.source)
    (cut : ∀ φ, Probe φ e.target → Fine ((u * φ) ∘ e) e.source) :
    Fine u e.target := by
  refine hu.fine e.open_target fun φ hp =>
    ⟨hu.probe e.open_target hp, hp.k.mul_left, fun a => ?_⟩
  let L := innerSL ℝ (I * a)
  have hk := hp.k.image_of_continuousOn (e.symm.continuousOn.mono hp.sub)
  have hz : EqOn ((u * φ) ∘ e) 0 (e.source \ e.symm '' tsupport φ) := by
    intro x hx
    have z : e x ∉ tsupport φ := fun hx' => hx.2 ⟨_, hx', e.left_inv hx.1⟩
    simp [image_eq_zero_of_notMem_tsupport z]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := e.target), h.integral,
    ← (cut φ hp).wedge (coord L) e.open_source hk
      (e.symm.mapsTo.mono_left hp.sub).image_subset hz 1 I]
  · apply integral_congr_ae
    have r := (hu.probe e.open_target hp).mono (subset_univ e.target)
    filter_upwards [h.ae, h.pull r.diff] with x hx d
    rw [carry, abs_of_pos (h.warm hx).pos, fderiv_comp x d (h.diff hx),
      (L.hasFDerivAt.comp x (h.diff hx).hasFDerivAt).fderiv]
    exact wedge_id _ _ _
  · intro x hx
    exact image_eq_zero_of_notMem_tsupport (f := fun x => fderiv ℝ (u * φ) x a)
      (fun hm => hx (hp.sub (tsupport_mul_subset_right (tsupport_fderiv_apply_subset ℝ a hm))))

lemma SeamRemoval.fine_comp (h : SeamRemoval K e e.source) (hu : Fine u e.target) :
    Fine (u ∘ e) e.source := by
  have hc : ContDiffOn ℝ 1 e.symm e.target :=
    fun _ hx => ((h.symm.smooth hx).of_le (by simp)).contDiffWithinAt
  apply h.symm.silky.fine (h.comp hu.rough)
  · intro L
    apply Fine.lip e.open_target
    exact (lipAt_iff e.open_target).mpr fun x hx =>
      (LipAt.smooth L.contDiff.contDiffAt).comp (h.symm.lip hx)
  · intro φ hp
    refine (hu.mul e.open_target (hp.c.comp_contDiffOn hc)).congr e.open_target fun x hx => ?_
    simp [e.right_inv hx]

/-- As in RegularOffNull, with the exceptional set contained in finitely many lines. -/
structure Layer (K : ℝ) (e : Gate) (U : Set ℂ) : Prop extends RegularOffNull K e U where
  thin : Lines (e.source \ U)

namespace Layer
variable (h : Layer K e U)
include h

lemma src (hu : Rough u e.source) (hl : ∀ x ∈ U, LipAt u x) : Fine u e.source :=
  Fine.lines e.open_source hu (h.thin.mono fun x hx => ⟨hx.1, fun hx' => hx.2 (hl x hx')⟩)

lemma from_target (hu : Rough u e.target) (hl : ∀ x ∈ e '' U, LipAt u x) :
    Fine (u ∘ e) e.source :=
  h.src (h.comp hu) fun _ hx => (hl _ ⟨_, hx, rfl⟩).comp (h.lip hx)

lemma tgt (hu : Rough u e.target) (hl : ∀ x ∈ e '' U, LipAt u x) : Fine u e.target := by
  refine h.fine hu (fun L => ?_) fun φ hp => ?_
  · exact h.from_target (Rough.smooth e.open_target L.contDiff.contDiffOn)
      fun _ _ => LipAt.smooth L.contDiff.contDiffAt
  · exact h.from_target ((hu.probe e.open_target hp).mono (subset_univ _))
      fun x hx => (hl x hx).mul (LipAt.smooth hp.c.contDiffAt)

lemma both (hu : LocallyLipschitzOn e.source u ∨
    LocallyLipschitzOn e.target (u ∘ e.symm)) :
    Fine u e.source ∧ Fine (u ∘ e.symm) e.target := by
  rcases hu with hu|hu
  · refine ⟨Fine.lip e.open_source hu, h.tgt (h.symm.comp (Rough.lip e.open_source hu))
      fun x hx => ?_⟩
    exact ((lipAt_iff e.open_source).mp hu _ (e.map_target (h.img hx))).comp (h.symm.lip hx)
  · exact ⟨(h.from_target (Rough.lip e.open_target hu) fun x hx =>
        (lipAt_iff e.open_target).mp hu x (h.img hx)).congr e.open_source
          (fun x hx => by simp [e.left_inv hx]), Fine.lip e.open_target hu⟩

lemma restrict (f : Gate) (eq : ⇑f = e) (sub : f.source ⊆ e.source) :
    Layer K f (f.source ∩ U) where
  one := h.one
  op := f.open_source.inter h.op
  sub := inter_subset_left
  full := h.inter_full sub
  smooth hx := by rw [eq]; exact h.smooth hx.2
  warm hx := by rw [eq]; exact h.warm hx.2
  thin := h.thin.mono fun _ hx => ⟨sub hx.1, fun h' => hx.2 ⟨hx.1, h'⟩⟩
  full' := by
    rw [← f.image_source_eq_target, eq, e.injOn.image_inter sub h.sub]
    simpa only [inter_eq_self_of_subset_left (e.mapsTo.mono_left sub).image_subset] using
      EventuallyEqSet.inter (EventuallyEqSet.refl _ (e '' f.source)) h.full'

end Layer

/-- Good subset of `s`, with complement removable for biholomorphisms. -/
structure Clear (s U : Set ℂ) : Prop where
  op : IsOpen U
  sub : U ⊆ s
  full : U =ᵐ[volume] s
  remove (t : Gate) (ht : t.source ⊆ s)
    (hg : ∀ z ∈ t.source ∩ U, AnalyticAt ℂ t z) :
    ∀ z ∈ t.source, AnalyticAt ℂ t z

lemma Clear.trivial (op : IsOpen s) : Clear s s :=
  ⟨op, subset_rfl, .rfl, fun _ ht hg z hz => hg z ⟨hz, ht hz⟩⟩

private lemma Layer.remove_full (h : Layer K e U) (t : Gate)
    (ht : t.source = e.target) (hg : ∀ z ∈ e '' U, AnalyticAt ℂ t z) :
    ∀ z ∈ t.source, AnalyticAt ℂ t z := by
  have ht' := SeamRemoval.holo h.op_img (ht.symm ▸ h.img) (ht.symm ▸ h.full') hg
  have fine (L : ℂ →L[ℝ] ℝ) : Fine (L ∘ t) t.source := by
    have r := ht'.comp (Rough.smooth t.open_target L.contDiff.contDiffOn)
    rw [ht] at r ⊢
    exact h.tgt r (fun x hx => (LipAt.smooth L.contDiff.contDiffAt).comp (ht'.lip hx))
  have d := weyl t.open_source (fine reCLM) (fine imCLM)
    (ht'.ae.mono fun x hx => (hg x hx).differentiableAt)
  exact fun z hz => DifferentiableOn.analyticAt (fun _ hy => (d _ hy).differentiableWithinAt)
    (t.open_source.mem_nhds hz)

lemma Layer.clear (h : Layer K e U) : Clear e.target (e '' U) := by
  refine ⟨h.op_img, h.img, h.full', fun t sub hg => ?_⟩
  let f := (e.symm.restrOpen t.source t.open_source).symm
  have ht : t.source = f.target := (inter_eq_self_of_subset_right sub).symm
  refine (h.restrict f rfl inter_subset_left).remove_full t ht ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hg _ ⟨ht.symm ▸ f.map_source hx.1, _, hx.2, rfl⟩

open Arcs.Surface.Riemann in
lemma Clear.both {r V : Set ℂ} (hs : Clear s U) (hr : Clear r V)
    (t : Gate) (ht : t.source ⊆ s) (ht' : t.target ⊆ r)
    (hg : ∀ z ∈ t.source ∩ U, t z ∈ V → AnalyticAt ℂ t z) :
    ∀ z ∈ t.source, AnalyticAt ℂ t z := by
  let f := t.restrOpen U hs.op
  refine hs.remove t ht (fun x hx => ?_)
  change x ∈ f.source at hx
  rw [← f.left_inv hx]
  refine analytic_symm (e := f.symm) (f.map_source hx)
    (hr.remove f.symm (inter_subset_left.trans ht') ?_ _ (f.map_source hx))
  intro y hy
  rw [← f.right_inv hy.1]
  exact analytic_symm (f.map_target hy.1)
    (hg _ (f.map_target hy.1) (show f (f.symm y) ∈ V by rw [f.right_inv hy.1]; exact hy.2))

lemma den_one : Measurable (den 1 u) := by
  unfold den
  simp only [Pi.one_apply, Op.inverse_one, Op.det_one, abs_one, mul_one]
  exact ((measurable_fderiv ℝ u).norm.pow_const 2).div_const _

lemma ae_carry (hu : Measurable u) :
    AEMeasurable (carry e u) (volume.restrict e.source) :=
  (ContinuousLinearMap.continuous_det.abs.measurable.comp
    (measurable_fderiv ℝ _)).aemeasurable.mul
    (hu.comp_aemeasurable (e.continuousOn.aemeasurable e.open_source.measurableSet))

variable {g : ℂ → Op}

lemma Layer.den_carry (h : Layer K e U)
    (he : ∀ z ∈ U, Tint (g z) (fderiv ℝ e z))
    (hu : Rough u e.source) (hv : Rough (u ∘ e.symm) e.target) :
    den g u =ᵐ[volume.restrict e.source] carry e (den 1 (u ∘ e.symm)) := by
  filter_upwards [h.ae, hu.diff, h.pull hv.diff] with z hz du dv
  obtain ⟨a, ha, eq⟩ := tint_iff.mp (he z hz)
  rw [carry, den, den, ← dirichlet_real du, ← dirichlet_real dv, mul_comm,
    ← dirichlet_comp ((h.smooth hz).of_le (by simp)) (h.warm hz).pos.ne'
      (norm_pos_iff.mpr ha) (g := g)]
  · exact dirichlet_congr rfl ((e.eventually_left_inverse (h.sub hz)).mono
      fun w ew => (congrArg u ew).symm)
  · intro v
    simp [eq]

@[expose] def window (φ : ℂ ≃ₜ ℂ) (hs : IsOpen s) : Gate :=
  φ.toOpenPartialHomeomorphOfImageEq _ hs _ rfl

lemma Layer.transfers {φ : ℂ ≃ₜ ℂ} {hs : IsOpen s}
    (h : Layer K (window φ hs) U)
    (hφ : ∀ z ∈ U, Tint (g z) (fderiv ℝ φ z)) :
    Transfers s g φ where
  conform := h.ae.mono fun x hx => ⟨h.diff hx, tint_iff.mp (hφ x hx)⟩
  scalar := by
    intro t u op sub hl
    let f := window φ op
    have hd := h.restrict f rfl sub
    obtain ⟨hu, hv⟩ := hd.both hl
    have eq := hd.den_carry (fun x hx => hφ x hx.2) hu.rough hv.rough
    exact ⟨hu, hv, (ae_carry den_one).congr eq.symm, den_one.aemeasurable,
      (lintegral_congr_ae (eq.fun_comp ENNReal.ofReal)).trans (hd.lintegral _).symm⟩

/-! ## Building the quasiconformal solution -/

/-- A smooth germ, conformal for the given frame at the given point. -/
structure Coat (A : Op) (f : ℂ → ℂ) (x : ℂ) : Prop where
  ne : A.det ≠ 0
  smooth : ContDiffAt ℝ ∞ f x
  tint : Tint A (fderiv ℝ f x)

namespace Coat
variable {A : Op} {f k : ℂ → ℂ} (h : Coat A f x)
include h

lemma regular : (fderiv ℝ f x).det ≠ 0 := by
  obtain ⟨_, hne, eq⟩ := h.tint
  rw [eq, det_smul]
  exact mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr hne)) h.ne

lemma diff : DifferentiableAt ℝ f x := h.smooth.differentiableAt (by simp)

lemma congr (he : k =ᶠ[𝓝 x] f) : Coat A k x :=
  ⟨h.ne, h.smooth.congr_of_eventuallyEq he, by rw [he.fderiv_eq]; exact h.tint⟩

lemma post (hx : f x ∈ e.source) (ha : AnalyticAt ℂ e (f x)) : Coat A (e ∘ f) x := by
  refine ⟨h.ne, (ha.contDiffAt.restrict_scalars ℝ).comp x h.smooth, ?_⟩
  rw [fderiv_comp x (ha.differentiableAt.restrictScalars ℝ) h.diff]
  apply h.tint.trans
  simpa only [one_mul] using! (tint_holo ha.differentiableAt
    (Arcs.Surface.Riemann.deriv_ne hx ha)).mul_right (fderiv ℝ f x)

/-- Compatibility of coordinates which are conformal for the same frame. -/
lemma split (hd : DifferentiableAt ℝ (k ∘ f) x)
    (ht : Tint A (fderiv ℝ (k ∘ f) x)) : DifferentiableAt ℂ k (f x) := by
  have df : HasFDerivAt f
      ((fderiv ℝ f x).toContinuousLinearEquivOfDetNeZero h.regular : Op) x :=
    h.diff.hasFDerivAt
  let g := h.smooth.toOpenPartialHomeomorph f df (by simp)
  have hx : x ∈ g.source := h.smooth.mem_toOpenPartialHomeomorph_source df _
  obtain ⟨c, _⟩ := regular_inv hx h.smooth h.regular
  have d : DifferentiableAt ℝ k (g x) := by
    apply ((show DifferentiableAt ℝ (k ∘ g) (g.symm (g x)) by rw [g.left_inv hx]; exact hd).comp
      (g x) (c.differentiableAt (by simp))).congr_of_eventuallyEq
    filter_upwards [g.eventually_right_inverse (g.map_source hx)] with y hy
    simp [hy]
  change DifferentiableAt ℝ k (f x) at d
  rw [fderiv_comp x d h.diff] at ht
  change Tint A (fderiv ℝ k (f x) * _) at ht
  have t := (h.tint.symm.trans ht).mul_right (fderiv ℝ f x).inverse
  rw [mul_assoc, Op.mul_inverse_self h.regular, mul_one] at t
  exact t.holo d

lemma split' (hc : Coat A (k ∘ f) x) : DifferentiableAt ℂ k (f x) :=
  h.split hc.diff hc.tint

end Coat

/-- Warm smooth frame on open good set. -/
structure BoundedDistortionField (K : ℝ) (g : ℂ → Op) (U : Set ℂ) : Prop where
  op : IsOpen U
  smooth {z : ℂ} : z ∈ U → ContDiffAt ℝ ∞ g z
  warm {z : ℂ} : z ∈ U → Warm K (g z)

@[expose] def Mill (K C α : ℝ) : Prop :=
  ∀ ⦃g : ℂ → Op⦄ ⦃U : Set ℂ⦄, BoundedDistortionField K g U → ∃ φ : ℂ ≃ₜ ℂ,
    Ratio C α φ ∧ ∀ z ∈ U, Coat (g z) φ z

private lemma sample (hK : 1 ≤ K) (h : BoundedDistortionField K g U) (hs : IsCompact s) (sub : s ⊆ U) :
    ∃ φ : ℂ ≃ₜ ℂ, SeamRemoval K φ.toOpenPartialHomeomorph univ ∧
      φ 0 = 0 ∧ φ 1 = 1 ∧ ∀ z ∈ s, Coat (g z) φ z := by
  obtain ⟨f, hf, cf, bf, ef⟩ := cutoff h.op hs sub
  let μ z := f z • tint (g z)
  have c : ContDiff ℝ ∞ μ := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ U
    · exact cf.contDiffAt.smul ((tint_smooth (h.warm hz).pos).comp z (h.smooth hz))
    · refine (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hf.out hz] with w hw
      simp [μ, hw]
  have b (z) : ‖μ z‖ ≤ hue K := by
    by_cases hz : z ∈ U
    · dsimp only [μ]
      rw [norm_smul, Real.norm_of_nonneg (bf z).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (bf z).2).trans (h.warm hz).tint_le
    · simp [μ, (hf.out hz).eq_of_nhds, (hue_mem hK).1]
  obtain ⟨r, hr, supp⟩ := hf.k.isBounded.subset_closedBall_lt 0 0
  obtain ⟨φ, zf, of', sm, wa, eq⟩ := solvent hK hr ⟨c, (tsupport_smul_subset_left _ _).trans supp⟩ b
  refine ⟨φ, ⟨hK, isOpen_univ, subset_rfl, .rfl, fun _ => sm.contDiffAt, fun _ => wa _⟩,
    zf, of', fun z hz => ?_⟩
  have gp := (h.warm (sub hz)).pos
  have e : f z = 1 := subset_of_mem_nhdsSet ef hz
  exact ⟨gp.ne', sm.contDiffAt, tint_eq gp (wa z).pos (by simp [eq, μ, e])⟩

private lemma fix_coat {ι : Type} {l : Filter ι} [l.NeBot]
    {v : ι → ℂ ≃ₜ ℂ} {φ ψ : ℂ ≃ₜ ℂ}
    (hlim : TendstoLocallyUniformly (fun i => ⇑(v i)) φ l)
    (hs : IsOpen s) (hc : ∀ x ∈ s, Coat (g x) ψ x)
    (hv : ∀ᶠ i in l, ∀ x ∈ s, Coat (g x) (v i) x)
    (hx : x ∈ s) : Coat (g x) φ x := by
  let e := (ψ.symm.trans φ).toOpenPartialHomeomorph
  have ha : AnalyticAt ℂ e (ψ x) := by
    have op := ψ.isOpenMap _ hs
    refine ((hlim.comp _ ψ.symm.continuous).tendstoLocallyUniformlyOn.differentiableOn ?_
      op).analyticAt (op.mem_nhds (mem_image_of_mem _ hx))
    filter_upwards [hv] with i hi
    rintro _ ⟨y, hy, rfl⟩
    exact ((hc y hy).split' ((hi y hy).congr
      (.of_forall (by simp)))).differentiableWithinAt
  exact ((hc x hx).post (mem_univ _) ha).congr
    (.of_forall (by simp [e]))

theorem mill (K : ℝ) (hK : 1 ≤ K) :
    ∃ C > 1, ∃ α ∈ Ioo (0:ℝ) 1, Mill K C α := by
  obtain ⟨C, hC, α, hα, qs⟩ := qs_ink K (zero_le_one.trans hK)
  refine ⟨C, hC, α, hα, fun g U h => ?_⟩
  let ι := {s : Set ℂ // IsCompact s ∧ s ⊆ U}
  have : Nonempty ι := ⟨⟨_, isCompact_empty, empty_subset _⟩⟩
  have : IsDirectedOrder ι :=
    ⟨fun i j => ⟨⟨_, i.property.1.union j.property.1, union_subset i.property.2 j.property.2⟩,
      subset_union_left, subset_union_right⟩⟩
  choose v hb h0 h1 hc using fun i : ι => sample hK h i.property.1 i.property.2
  have rat (i : ι) : Ratio C α (v i) := by
    have f := (hb i).shrinks
    have b : Shrinks K (v i).symm := SeamRemoval.shrinks (hb i).symm
    exact ⟨qs _ f b, qs _ b f, h0 i, h1 i⟩
  obtain ⟨φ, hr, hl⟩ := Ratio.limit (Ultrafilter.of atTop) hα.1 rat
  refine ⟨φ, hr, fun z hz => ?_⟩
  obtain ⟨t, ht, hz', sub⟩ := exists_compact_subset h.op hz
  let i : ι := ⟨_, ht, sub⟩
  refine fix_coat hl isOpen_interior (fun x hx => hc i x (interior_subset hx)) ?_ hz'
  exact Ultrafilter.of_le _ ((eventually_ge_atTop i).mono fun j hij x hx =>
    hc j x (hij (interior_subset hx)))

lemma BoundedDistortionField.layer (hK : 1 ≤ K) (h : BoundedDistortionField K g U)
    {C α : ℝ} (hC : 0 < C) (hα : 0 < α) {φ : ℂ ≃ₜ ℂ}
    (hr : Ratio C α φ) (hc : ∀ z ∈ U, Coat (g z) φ z)
    (op : IsOpen s) (sub : U ⊆ s) (hl : Lines (s \ U)) :
    Layer K (window φ op) U where
  one := hK
  op := h.op
  sub := sub
  full := (EventuallyLE.antisymm (Eventually.of_forall fun _ hx => sub hx)
    (ae_le_set.mpr (lines_null hl)))
  smooth hx := (hc _ hx).smooth
  warm hx := (h.warm hx).of_tint (hc _ hx).tint
  thin := hl
  full' := by
    change φ '' U =ᵐ[volume] φ '' s
    refine EventuallyLE.antisymm (Eventually.of_forall fun _ hx => image_mono sub hx)
      (ae_le_set.mpr ?_)
    rw [← image_sdiff φ.injective]
    exact hr.fwd.image_null hC hα hl

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus
