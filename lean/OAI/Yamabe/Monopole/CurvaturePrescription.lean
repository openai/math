module

public import OAI.Yamabe.Monopole.CurvaturePrescriptionDef
public import OAI.Yamabe.Monopole.AlmostKahlerFrames
public import OAI.Yamabe.Monopole.CalibrationConditions
import OAI.Yamabe.Monopole.AlmostKahlerFrameBasic
import OAI.Yamabe.Monopole.PrescriptionPullback
import OAI.Yamabe.Manifolds.Bundle.VectorSections
import OAI.Yamabe.Manifolds.Bundle.NonlinearMaps
import OAI.Yamabe.Manifolds.Smooth.Operations
import OAI.Yamabe.Monopole.GaugeActions
import OAI.Yamabe.Monopole.GaugeGroupAd

namespace OAI

/-! Smoothness, naturality and estimates for the calibrated prescription. -/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

public section
namespace Yamabe.Monopole.TwistedAlmostKahler
open Manifolds
open Filter Topology
open scoped Yamabe.NormedInstances

variable {k : Calibration.Coefficients}

private theorem coefficients_geq (hk : k.CalibrationConditions) (t h : ℝ) :
    Prescription.GaugeEquivariant SpinGaugeGroup.pos SpinGaugeGroup.selfDual (k.prescription t h) := by
  intro g v
  obtain ⟨u,rfl⟩ := GaugeGroup.proj_surjective g
  rw [SpinGaugeGroup.pos_gauge, Spinor.gauge_proj, hk.prescription_gaugeLift]
  have had : SpinGaugeGroup.selfDual (SpinGaugeGroup.gauge (GaugeGroup.proj u)) = DualityComponents.mapG (CoveringGaugeGroup.ad u) := by
    rw [SpinGaugeGroup.selfDual_gauge, GaugeGroup.ad_proj]
  rw [had]

private theorem coefficients_pin (hk : k.CalibrationConditions) (t h : ℝ) (s : Spin4)
    (hs : s.1.Pin2) :
    Prescription.rotate SpinGaugeGroup.pos SpinGaugeGroup.selfDual (Spin4.rot s) (k.prescription t h) = k.prescription t h := by
  have hsd : SpinGaugeGroup.selfDual (SpinGaugeGroup.spin s) = DualityComponents.spin s.1 := by
    rw [SpinGaugeGroup.selfDual_spin, DualityComponents.rot_rot]
  funext v
  obtain ⟨w,rfl⟩ := (SpinGaugeGroup.pos (SpinGaugeGroup.spin s)).surjective v
  rw [← SpinGaugeGroup.rot_spin, (coefficients_geq hk t h).rotate_apply, hsd, SpinGaugeGroup.pos_spin]
  rcases (Sp1.pin2_iff _).mp hs with ⟨z,hz⟩|⟨z,hz⟩
  · rw [hz, Spinor.spin_diag, hk.prescription_phase]
  · rw [hz, map_mul, map_mul, cle_mul_apply, cle_mul_apply, Spinor.spin_j, Spinor.spin_diag,
      hk.prescription_phase, hk.prescription_j]

section Point
variable {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem prescription_pull (k : Calibration.Coefficients) (t H : ℝ)
    (L : F →L[ℝ] E) (a : TwistedAlmostKahler E) (θ : E →L[ℝ] E4) (hL : L.IsInvertible) :
    prescription k t H (pull L a) (θ ∘L L) = prescription k t H a θ := by
  rw [prescription, prescription, adapt_pull _ _ _ hL]
  rfl

theorem geq_prescription (hk : k.CalibrationConditions) (t H : ℝ) (a : TwistedAlmostKahler E)
    (θ : E →L[ℝ] E4) :
    Prescription.GaugeEquivariant SpinGaugeGroup.pos SpinGaugeGroup.selfDual (prescription k t H a θ) :=
  (coefficients_geq hk _ _).rotate _

variable {a : TwistedAlmostKahler E} {θ : E →L[ℝ] E4}

theorem norm_prescription (hk : k.CalibrationConditions) {H L : ℝ}
    (hl : k.lowerThreshold ≤ H * a.q) (hu : H * a.q ≤ L)
    (t : ℝ) (θ : E →L[ℝ] E4) (v : Spinor) :
    ‖prescription k t H a θ v‖ ≤ k.estimateConstant L * (1 + ‖v‖ ^ 2) := by
  obtain ⟨w,rfl⟩ := (SpinGaugeGroup.pos (SpinGaugeGroup.split (a.adapt θ))).surjective v
  rw [prescription, Prescription.rotate, ContinuousLinearEquiv.symm_apply_apply, SpinGaugeGroup.norm_pos]
  rw [SpinGaugeGroup.norm_selfDual]
  exact hk.norm_prescription hl hu t w

theorem quartic (hk : k.CalibrationConditions) {H L : ℝ}
    (hl : k.lowerThreshold ≤ H * a.q) (hu : H * a.q ≤ L)
    (t : ℝ) (θ : E →L[ℝ] E4) (v : Spinor) :
    (k.estimateConstant L)⁻¹ * ‖v‖ ^ 4 - k.estimateConstant L ≤
      inner ℝ (prescription k t H a θ v) (Spinor.moment v) := by
  obtain ⟨w,rfl⟩ := (SpinGaugeGroup.pos (SpinGaugeGroup.split (a.adapt θ))).surjective v
  rw [prescription, Prescription.rotate, ContinuousLinearEquiv.symm_apply_apply, SpinGaugeGroup.norm_pos]
  rw [SpinGaugeGroup.moment_pos, SpinGaugeGroup.inner_selfDual]
  exact hk.quartic hl hu t w

private theorem in_adapted (h : Regular a θ) (hk : k.CalibrationConditions)
    {r : SO4} (hr : Adapted a θ r) (t H : ℝ) :
    prescription k t H a θ = Prescription.rotate SpinGaugeGroup.pos SpinGaugeGroup.selfDual r (k.prescription t (H * a.q)) := by
  obtain ⟨s,hs⟩ := Spin4.surjective_rot (r⁻¹ * a.adapt θ)
  have spin := (h.adapted_iff h.adapted s hs).mp hr
  have he : a.adapt θ = r * Spin4.rot s := by rw [hs, mul_inv_cancel_left]
  rw [prescription, he, Prescription.rotate_mul, coefficients_pin hk _ _ s spin]

theorem Regular.prescription_eq (h : Regular a θ) (hk : k.CalibrationConditions)
    {r : SpinGaugeGroup} (hr : Adapted a θ (SpinGaugeGroup.rot r)) (t H : ℝ) (v : Spinor) :
    SpinGaugeGroup.selfDual r⁻¹ (prescription k t H a θ v) =
      k.prescription t (H * a.q) (SpinGaugeGroup.pos r⁻¹ v) := by
  rw [in_adapted h hk hr, (coefficients_geq hk _ _).rotate_eq]
  simp only [map_inv]
  exact (SpinGaugeGroup.selfDual r).symm_apply_apply _

theorem Regular.prescription_rotate (h : Regular a θ) (hk : k.CalibrationConditions)
    (r : SO4) (t H : ℝ) :
    prescription k t H a (SO4.mat r ∘L θ) =
      Prescription.rotate SpinGaugeGroup.pos SpinGaugeGroup.selfDual r (prescription k t H a θ) := by
  rw [in_adapted (h.rotate r) hk (h.adapted.rotate r), Prescription.rotate_mul]
  rfl

end Point

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [RegularModel X ⊤]
    {x : X}
variable {P : Bundle X SO4}

omit [FiniteDimensional ℝ E] in
private theorem smooth {Z : Type} [TopologicalSpace Z] [Space Z] {z : Z}
    (hk : k.CalibrationConditions) {Q : Bundle Z SO4} {r : Z → SO4} (hr : Q.SmoothFrameAt ⊤ r z)
    {a : Z → TwistedAlmostKahler E} {θ : Z → E →L[ℝ] E4}
    (hq : SmoothAt ⊤ (fun y => (a y).q) z)
    (ha : ∀ᶠ y in 𝓝 z, Regular (a y) (θ y) ∧ Adapted (a y) (θ y) (r y))
    {t H : Z → ℝ} (ht : SmoothAt ⊤ t z) (hH : SmoothAt ⊤ H z) :
    ((Q.push SpinGaugeGroup.split).push SpinGaugeGroup.pos).SmoothFiberMapAt ((Q.push SpinGaugeGroup.split).push SpinGaugeGroup.selfDual) ⊤
      (fun y => prescription k (t y) (H y) (a y) (θ y)) z := by
  have h0 : Bundle.SmoothFiberMapWithin 1 1 ⊤ (fun y => k.prescription (t y) (H y * (a y).q)) Set.univ z := by
    simp only [Bundle.SmoothFiberMapWithin, Set.insert_eq_of_mem (Set.mem_univ z), nhdsWithin_univ]
    filter_upwards [ht.eventually, (hH.mul hq).eventually] with y hy hy' v
    have hp : SmoothAt ⊤ (fun p : Z × Spinor => (t p.1, H p.1 * (a p.1).q, p.2)) (y,v) :=
      (hy.comp (smoothAt_fst (p := (y,v)))).prodMk ((hy'.comp (smoothAt_fst (p := (y,v)))).prodMk smoothAt_snd)
    exact ((Smooth.of_contDiff hk.smooth_prescription).comp_smoothAt hp).smoothWithin
  have hf := hr.push SpinGaugeGroup.split
  apply (Bundle.smoothFiberMapWithin_frame_iff ((hf.push SpinGaugeGroup.pos).smoothFrameWithin) ((hf.push SpinGaugeGroup.selfDual).smoothFrameWithin)).mpr
  apply h0.congr_of_eventuallyEq_insert
  rw [Set.insert_eq_of_mem (Set.mem_univ z), nhdsWithin_univ]
  filter_upwards [ha] with y hy
  funext v
  rw [in_adapted hy.1 hk hy.2, Prescription.rotate, ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply]

section Static
variable {a : X → TwistedAlmostKahler E}
    {θ : Solder X E4}

omit [FiniteDimensional ℝ E] in
theorem Valid.na_prescription (h : Valid θ.orient θ.metric a x) (hk : k.CalibrationConditions)
    (hP : P.RegularAt ⊤ x) (hθ : P.SmoothSolderAt ⊤ θ x)
    {t H : X → ℝ} (ht : SmoothAt ⊤ t x) (hH : SmoothAt ⊤ H x) :
    ((P.push SpinGaugeGroup.split).push SpinGaugeGroup.pos).SmoothFiberMapAt ((P.push SpinGaugeGroup.split).push SpinGaugeGroup.selfDual) ⊤
      (fun y => prescription k (t y) (H y) (a y) (θ y)) x := by
  obtain ⟨_,_,hp⟩ := h
  obtain ⟨r,hr,he⟩ := hp.frame hP hθ
  refine smooth (θ := θ) hk hr hp.q ?_ ht hH
  filter_upwards [hp.local_match, he] with _ hm he
  exact hm.regular_adapted he

end Static

variable {S : Type} [TopologicalSpace S] [Space S] {s : S}
variable {o : Orientation X} {a : S → X → TwistedAlmostKahler E}
    {θ : S → Solder X E4}

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
theorem FrameValidity.na_prescription (h : FrameValidity o (fun t => (θ t).metric) a s x)
    (ho : ∀ᶠ z in 𝓝 (s, x), o z.2 = (θ z.1).orient z.2) (hk : k.CalibrationConditions)
    (hP : P.RegularAt ⊤ x) (hθ : P.SolderFamilyAt ⊤ θ s x)
    {t H : S × X → ℝ} (ht : SmoothAt ⊤ t (s, x)) (hH : SmoothAt ⊤ H (s, x)) :
    (((P.push SpinGaugeGroup.split).push SpinGaugeGroup.pos).pull Prod.snd).SmoothFiberMapAt
      (((P.push SpinGaugeGroup.split).push SpinGaugeGroup.selfDual).pull Prod.snd) ⊤
      (fun z : S × X => prescription k (t z) (H z) (a z.1 z.2) (θ z.1 z.2)) (s, x) := by
  obtain ⟨_,_,hp⟩ := h
  obtain ⟨r,hr,he⟩ := hp.frame ho hP hθ
  refine smooth (a := Function.uncurry a) (θ := Function.uncurry θ) hk hr hp.q ?_ ht hH
  filter_upwards [hp.local_match, he] with _ hm he
  exact hm.regular_adapted he

end Yamabe.Monopole.TwistedAlmostKahler

end
end OAI
