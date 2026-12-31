module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Pin
public import OAI.NumberTheory.Langlands.RayDefs
public import OAI.NumberTheory.Langlands.Velocity
public import OAI.NumberTheory.Langlands.Normal.Gaussian
import OAI.NumberTheory.Langlands.IsGeoLine.LineMeter
import OAI.NumberTheory.Langlands.BT.CAT
import OAI.NumberTheory.Langlands.CAT0Line
import OAI.NumberTheory.Langlands.MeterScoreGrid

/-!
# A pin for an extreme weather event
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crop

open CategoryTheory.Langlands Geometry.Langlands

open FB Rack ProbabilityTheory MeasureTheory
open scoped Ac

variable [GenericKit.{0}] [LMS.CompletionTheory.{0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]

variable {A : Row (FB C)}

private lemma pin_meter (m : Meter (Sb (gen C A.obj)) ℝ)
    (h : (LForm.base A.obj).IntegralMeter m)
    (e : Set ℝ) (he : MeasurableSet e) (hm : 0 < m.measure.real e) :
    ∃ (B : Row (FB C)) (r : Pin A B),
      B.dim = m.measure.real e ∧ r.p ≫ₐ r.i = m.proj e := by
  let y := (LForm.base A.obj).restrict (m.cell e).incl_monic
  rw [m.measureReal_apply he, Sb.rk_bot, sub_zero] at hm ⊢
  obtain ⟨B, ⟨d⟩⟩ := LForm.exists_coord y hm
  let p := (m.cell e).lift _ (m.proj_range e).le
  have hp : (LForm.base A.obj).Integral y p := by
    rw [LForm.integral_restrict_iff,Sb.lift_incl]
    exact h e
  let r : Pin A B :=
    { i := d.iso.hom ≫ₐ (m.cell e).incl
      p := p ≫ₐ d.iso.inv
      left := by
        have : (m.cell e).incl ≫ₐ p = aid _ := (m.cell e).incl_monic.cancel.mp (by simp [p])
        rw [Mor.seq_assoc, ← Mor.seq_assoc (m.cell e).incl,this]; simp
      pin := by
        rw [skin_0,skin_0,CForm.integral_mk]
        exact d.integral_hom.seq (LForm.restrict_integral ..)
      pout := by
        rw [skin_0,skin_0,CForm.integral_mk]
        exact hp.seq d.integral_inv }
  exact ⟨B,r,d.len_eq_dim.symm,by simp [r,p]⟩

omit [GenericKit] [LMS.CompletionTheory] in
private lemma gaussian_event {c : ℝ} (hc : 0 ≤ c) (s : Side) (k : ℝ) :
    ∃ e : Set ℝ, MeasurableSet e ∧
      Normal.tail k ≤ (gaussianReal 0 (c^2).toNNReal).real e ∧
      ∀ z ∈ e, s.LE z (-s.orient (c*k)) := by
  cases s
  · refine ⟨Set.Iic (-(c*k)), measurableSet_Iic, ?_, fun _ h => h⟩
    rw [← Normal.gaussian_Ici, ← neg_sq c, Normal.gaussian_sq,
      Measure.real, Measure.real, Measure.map_apply (by fun_prop) measurableSet_Iic]
    refine measureReal_mono ?_
    intro z hz
    show -c*z ≤ -(c*k)
    rw [neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_left hz hc)
  · refine ⟨Set.Ici (c*k), measurableSet_Ici, ?_, fun z h => ?_⟩
    · rw [← Normal.gaussian_Ici, Normal.gaussian_sq, Measure.real, Measure.real,
        Measure.map_apply (by fun_prop) measurableSet_Ici]
      exact measureReal_mono (fun _ hx => mul_le_mul_of_nonneg_left hx hc)
    · show - -(c*k) ≤ z
      rwa [neg_neg]

attribute [local instance] BT.Flat.cat

variable [VelocityKit.{0}]

lemma polarCell {c : ℝ} (hc : 0 ≤ c) (k : ℝ) (s : Side)
    (w : ℝ → system C A) (h : IsGeoLine (fun t => A.asCell (w t)))
    (start : w 0 = 0)
    (realized : ∀ t, ∃ Y, skin (w t) = Finish.mk Y)
    (dis : displacement (A.asCell (w 0)) (A.asCell (w 1)) =
      gaussianReal 0 (c^2).toNNReal) :
    ∃ (B : Row (FB C)) (r : Pin A B), Normal.tail k ≤ B.dim ∧
      (∀ t, 0 ≤ t → s.LE (r.crop s (w t)) (shift 0 (-s.orient (c*k) * t))) ∧
      ∀ x : system C A,
        GeoParallel (fun t => A.asCell (w t)) (A.asCell x) →
        (∃ Y, skin x = Finish.mk Y) →
        r.crop .pos x = r.crop .neg x := by
  obtain ⟨e,he,hm,hpolar⟩ := gaussian_event hc s k
  obtain ⟨m,g⟩ := h.exists_marks
  have μ : m.measure = gaussianReal 0 (c^2).toNNReal := by
    rw [← m.law_score,← g.pos,
      ← LForm.velocity_displacement_one _ (A.asCell (w 0)),
      IsometryEquiv.apply_symm_apply,h.ray.titsEnd_ray zero_le_one,dis]
  rw [← μ] at hm
  have o : (A.asCell (w 0)).val = Finish.mk (LForm.base A.obj) := by
    rw [start]
    exact skin_0 A
  obtain ⟨B,r,d,p⟩ := pin_meter _ (g.integralMeter (h.parallel 0) o) e he
    ((Normal.tail_pos k).trans_le hm)
  refine ⟨B,r,d.symm ▸ hm, ?_, ?_⟩
  · intro t ht
    obtain ⟨Y,hY⟩ := realized t
    have slide_y : (slide (fun u => A.asCell (w u)) (A.asCell (w 0)) t).val = Finish.mk Y := by
      rw [h.slide_line,zero_add]
      exact hY
    rw [mul_comm _ t]
    cases s
    · rw [← r.crop_0 .neg,← r.crop_shift]
      apply r.sandwiched
      rw [p,hY,skin_shift,skin_0,Finish.eshift_mk,CForm.integral_mk]
      exact g.from_slide (h.parallel 0) o slide_y he (Filter.Eventually.of_forall fun z hz =>
        mul_le_mul_of_nonneg_left (hpolar z hz) ht)
    · rw [← r.crop_0 .pos,← r.crop_shift]
      apply r.sandwiched
      rw [p,hY,skin_shift,skin_0,Finish.eshift_mk,CForm.integral_mk]
      exact g.to_slide (h.parallel 0) o slide_y he (Filter.Eventually.of_forall fun z hz =>
        mul_le_mul_of_nonneg_left (hpolar z hz) ht)
  · rintro x hx ⟨Y,hY⟩
    refine le_antisymm (r.sandwiched ?_) (r.sandwich x)
    rw [p,hY,CForm.integral_mk]
    exact g.integralMeter hx hY e

end OAI.NumberTheory.Langlands.LatticeModifications.Crop
