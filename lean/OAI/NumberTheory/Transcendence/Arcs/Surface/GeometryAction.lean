module

public import OAI.NumberTheory.Transcendence.Arcs.Surface.Geometry
public import OAI.NumberTheory.Transcendence.Arcs.Surface.Action
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Geometry under linear deformations and changes of marking
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace SL2
/-! Determinant on the complex plane. -/

def actEquiv (g : G) : ℂ ≃L[ℝ] ℂ where
  __ := act g
  invFun := act g⁻¹
  left_inv := act_inv_act g
  right_inv := act_act_inv g
  continuous_invFun := (act _).continuous

lemma act_matrix (g : G) :
    LinearMap.toMatrix Complex.basisOneI Complex.basisOneI (act g).toLinearMap = g.val := by
  ext i j
  rw [LinearMap.toMatrix_apply]
  fin_cases i <;> fin_cases j <;> simp [re_act, im_act]

lemma act_det (g : G) : (act g).det = 1 := by
  change LinearMap.det (act g).toLinearMap = 1
  rw [← LinearMap.det_toMatrix Complex.basisOneI (act g).toLinearMap, act_matrix]
  exact g.prop

end SL2

namespace Arcs.Surface
open Curves (πpath)
open Topology Set MeasureTheory
open OAI.NumberTheory.Transcendence.SL2
open scoped unitInterval

namespace Raw

variable {B : Profile} (α : Raw B) {x y : B.X}

section linear

/-- Affine deformation, with linear coordinate change A. -/
def Deformed (β : Raw B) (A : ℂ ≃L[ℝ] ℂ) : Prop :=
  ∀ ⦃x y⦄ (p : πpath x y), β.c.ev p = A (α.c.ev p)

namespace Deformed

variable {α β : Raw B} {A : ℂ ≃L[ℝ] ℂ} (h : α.Deformed β A)
include h

lemma symm : β.Deformed α A.symm := fun _ _ p => by rw [h, A.symm_apply_apply]

lemma dev (p : Path x y) (t : I) : β.dev p t = A (α.dev p t) := h _

lemma straight {p : Path x y} (hp : α.Straight p) : β.Straight p := by
  intro t; rw [h.dev, hp, map_smul, h]

lemma straight_iff {p : Path x y} : β.Straight p ↔ α.Straight p :=
  ⟨h.symm.straight, h.straight⟩

lemma saddle {p : Path x y} (hp : α.Saddle p) : β.Saddle p :=
  ⟨hp.source, hp.target, hp.internal, h.straight hp.straight,
    by rw [h]; exact A.injective.ne hp.ne |>.trans_eq (map_zero A)⟩

lemma saddle_iff {p : Path x y} : β.Saddle p ↔ α.Saddle p := ⟨h.symm.saddle, h.saddle⟩

lemma cost {p : Path x y} {a} (hp : α.Cost p a) : β.Cost p (‖A.toContinuousLinearMap‖ * a) := by
  intro t u
  rw [h.dev, h.dev, dist_eq_norm_sub, ← map_sub, mul_assoc]
  exact (A.toContinuousLinearMap.le_opNorm _).trans (mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm_sub]; exact hp t u) (norm_nonneg _))

lemma length_le [PathGeometry] (p : πpath x y) :
    β.length p ≤ ‖A.toContinuousLinearMap‖ * α.length p := by
  obtain ⟨q,rfl,hq⟩ := α.exists_length p
  exact β.length_le (h.cost hq)

lemma d_le [PathGeometry] (x y : B.X) : β.d x y ≤ ‖A.toContinuousLinearMap‖ * α.d x y := by
  obtain ⟨p,hp⟩ := α.exists_d x y
  rw [← hp]
  exact (β.d_le_length p).trans (h.length_le p)

lemma sys_le [PathGeometry] : β.sys ≤ ‖A.toContinuousLinearMap‖ * α.sys := by
  obtain ⟨x,y,p,hp,e⟩ := α.exists_sys
  apply (β.sys_le (h.saddle hp)).trans
  rw [← e, h]
  exact A.toContinuousLinearMap.le_opNorm _

lemma vol_eq [AreaGeometry] :
    β.vol = ENNReal.ofReal |A.toContinuousLinearMap.det| • α.vol := by
  symm
  apply (β.areaMeasure_iff _).mp
  constructor
  · constructor
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  · rw [Measure.smul_apply, α.areaMeasure.marks, smul_zero]
  intro e hs he s sub
  let f := e.trans A.symm.toHomeomorph.toOpenPartialHomeomorph
  have hf : Primitive α.c f.source f := by
    intro x y p hp
    change _ = A.symm (e y) - A.symm (e x)
    rw [h.symm, he _ (hp.trans inter_subset_left), map_sub]
  have fs : s ⊆ f.source := fun _ hz => ⟨sub hz, trivial⟩
  have im : e '' s = A.toContinuousLinearMap '' (f '' s) := by
    rw [← image_comp]
    exact image_congr fun _ _ => (A.apply_symm_apply _).symm
  rw [Measure.smul_apply, α.areaMeasure.chart f (inter_subset_left.trans hs) hf fs, im,
    Measure.addHaar_image_continuousLinearMap]
  rfl

lemma area [AreaGeometry] : β.area = |A.toContinuousLinearMap.det| * α.area := by
  rw [Raw.area, h.vol_eq, Measure.real, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)]
  rfl

lemma close [LengthGeometry] :
    α.Close β ‖A.toContinuousLinearMap - ContinuousLinearMap.id ℝ ℂ‖ := by
  intro x y p
  rw [h]
  exact ((A.toContinuousLinearMap - ContinuousLinearMap.id ℝ ℂ).le_opNorm (α.c.ev p)).trans
    (mul_le_mul_of_nonneg_left (α.norm_ev_le_length p) (norm_nonneg _))

lemma close_pair [Geometry] {α' β' : Raw B}
    (h' : α'.Deformed β' A) {a} (hc : α.Close α' a) :
    β.Close β' (‖A.toContinuousLinearMap‖ * ‖A.symm.toContinuousLinearMap‖ * a) := by
  intro x y p
  rw [h, h', ← map_sub, mul_assoc, mul_assoc, mul_left_comm ‖A.symm.toContinuousLinearMap‖ a]
  exact (A.toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ((hc p).trans (mul_le_mul_of_nonneg_left
      (h.symm.length_le p) (α.close_nonneg hc))) (norm_nonneg _))

end Deformed
end linear

section sl

variable (g : G)

lemma deformed_sl : α.Deformed (g • α) (actEquiv g) := fun _ _ _ => rfl

lemma dev_sl (p : Path x y) (t : I) :
    (g • α).dev p t = act g (α.dev p t) := rfl

lemma straight_sl (p : Path x y) :
    (g • α).Straight p ↔ α.Straight p :=
  (α.deformed_sl g).straight_iff

lemma saddle_sl (p : Path x y) :
    (g • α).Saddle p ↔ α.Saddle p :=
  (α.deformed_sl g).saddle_iff

lemma length_sl_le [PathGeometry] (p : πpath x y) :
    (g • α).length p ≤ stretch g * α.length p :=
  (α.deformed_sl g).length_le p

lemma length_le_sl [PathGeometry] (p : πpath x y) :
    α.length p ≤ stretch g * (g • α).length p := by
  simpa using (g • α).length_sl_le g⁻¹ p

lemma d_sl_le [PathGeometry] (x y : B.X) :
    (g • α).d x y ≤ stretch g * α.d x y :=
  (α.deformed_sl g).d_le x y

lemma sys_sl_le [PathGeometry] : (g • α).sys ≤ stretch g * α.sys :=
  (α.deformed_sl g).sys_le

lemma sys_le_sl [PathGeometry] : α.sys ≤ stretch g * (g • α).sys := by
  simpa using (g • α).sys_sl_le g⁻¹

lemma vol_sl [AreaGeometry] : (g • α).vol = α.vol := by
  have e : (actEquiv g).toContinuousLinearMap.det = 1 := act_det g
  simp [(α.deformed_sl g).vol_eq, e]

lemma area_sl [AreaGeometry] : (g • α).area = α.area := by simp [area, vol_sl]

lemma close_sl [LengthGeometry] : α.Close (g • α) ‖act g - ContinuousLinearMap.id ℝ ℂ‖ :=
  (α.deformed_sl g).close

lemma Close.sl [Geometry] {α β : Raw B} {a} (h : α.Close β a) (g : G) :
    (g • α).Close (g • β) (stretch g ^ 2 * a) := by
  have k := (α.deformed_sl g).close_pair (β.deformed_sl g) h
  change (g • α).Close (g • β) (stretch g * stretch g⁻¹ * a) at k
  simpa [sq] using k

end sl

section radius
variable (r : Radius)

def scaleEquiv : ℂ ≃L[ℝ] ℂ :=
  Units.mk0 (r : ℝ) r.prop.ne' • ContinuousLinearEquiv.refl ℝ ℂ

lemma scaleEquiv_norm : ‖(scaleEquiv r).toContinuousLinearMap‖ = (r : ℝ) := by
  change ‖(r : ℝ) • ContinuousLinearMap.id ℝ ℂ‖ = _
  rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_of_nonneg r.prop.le]

lemma scaleEquiv_det : (scaleEquiv r).toContinuousLinearMap.det = (r : ℝ)^2 := by
  change LinearMap.det ((r : ℝ) • LinearMap.id : ℂ →ₗ[ℝ] ℂ) = _
  simp [LinearMap.det_smul]

lemma deformed_radius : α.Deformed (r • α) (scaleEquiv r) := fun _ _ _ => rfl

lemma dev_radius (p : Path x y) (t : I) :
    (r • α).dev p t = (r : ℝ) • α.dev p t := rfl

lemma straight_radius (p : Path x y) :
    (r • α).Straight p ↔ α.Straight p :=
  (α.deformed_radius r).straight_iff

lemma saddle_radius (p : Path x y) :
    (r • α).Saddle p ↔ α.Saddle p :=
  (α.deformed_radius r).saddle_iff

private lemma scale_both (f : Raw B → ℝ)
    (h : ∀ (α : Raw B) r, f (r • α) ≤ ‖(scaleEquiv r).toContinuousLinearMap‖ * f α) :
    f (r • α) = (r : ℝ) * f α := by
  simp_rw [scaleEquiv_norm] at h
  refine (h α r).antisymm ((le_inv_mul_iff₀ r.prop).mp ?_)
  simpa using h (r • α) r⁻¹

lemma length_radius [PathGeometry] (p : πpath x y) :
    (r • α).length p = (r : ℝ) * α.length p :=
  α.scale_both r (fun α => α.length p) fun α r => (α.deformed_radius r).length_le p

lemma d_radius [PathGeometry] (x y : B.X) :
    (r • α).d x y = (r : ℝ) * α.d x y :=
  α.scale_both r (fun α => α.d x y) fun α r => (α.deformed_radius r).d_le x y

lemma sys_radius [PathGeometry] :
    (r • α).sys = (r : ℝ) * α.sys :=
  α.scale_both r sys fun α r => (α.deformed_radius r).sys_le

lemma vol_radius [AreaGeometry] :
    (r • α).vol = ENNReal.ofReal ((r : ℝ)^2) • α.vol := by
  rw [(α.deformed_radius r).vol_eq, scaleEquiv_det, abs_of_nonneg (sq_nonneg _)]

lemma area_radius [AreaGeometry] :
    (r • α).area = (r : ℝ)^2 * α.area := by
  rw [(α.deformed_radius r).area, scaleEquiv_det, abs_of_nonneg (sq_nonneg _)]

lemma close_radius [LengthGeometry] : α.Close (r • α) |(r : ℝ) - 1| := by
  have h := (α.deformed_radius r).close
  change α.Close _ ‖(r : ℝ) • ContinuousLinearMap.id ℝ ℂ - _‖ at h
  have e := sub_smul (r : ℝ) (1 : ℝ) (ContinuousLinearMap.id ℝ ℂ)
  rw [one_smul] at e
  rwa [← e, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs] at h

lemma Close.radius [Geometry] {α β : Raw B} {a} (h : α.Close β a) (r : Radius) :
    (r • α).Close (r • β) a := by
  have k := (α.deformed_radius r).close_pair (β.deformed_radius r) h
  have e : ‖(scaleEquiv r).symm.toContinuousLinearMap‖ = ((r : ℝ))⁻¹ :=
    scaleEquiv_norm r⁻¹
  rwa [e, scaleEquiv_norm, mul_inv_cancel₀ r.prop.ne', one_mul] at k

end radius

section remark
variable (e : Remark B)

lemma dev_remark (p : Path x y) (t : I) :
    (e • α).dev (p.map e.homeo.continuous) t = α.dev p t :=
  e.push_ev_path α.c (.mk (p.subpath 0 t))

lemma straight_remark (p : Path x y) :
    (e • α).Straight (p.map e.homeo.continuous) ↔ α.Straight p := by
  have k : (e • α).c.ev (.mk (p.map e.homeo.continuous)) = α.c.ev (.mk p) :=
    e.push_ev_path α.c (.mk p)
  simp_rw [Straight, dev_remark, k]

lemma ev_remark (p : Path x y) :
    (e • α).c.ev (.mk (p.map e.homeo.continuous)) = α.c.ev (.mk p) :=
  e.push_ev_path α.c (.mk p)

lemma saddle_remark (p : Path x y) :
    (e • α).Saddle (p.map e.homeo.continuous) ↔ α.Saddle p := by
  constructor
  · intro h
    refine ⟨(e.marks_iff _).mp h.source, (e.marks_iff _).mp h.target, ?_,
      (α.straight_remark ..).mp h.straight, ?_⟩
    · exact fun t a b m => h.internal t a b (e.marks m)
    · rw [← α.ev_remark e]
      exact h.ne
  · intro h
    refine ⟨e.marks h.source, e.marks h.target, ?_,
      (α.straight_remark ..).mpr h.straight, ?_⟩
    · exact fun t a b m => h.internal t a b ((e.marks_iff _).mp m)
    · rw [α.ev_remark]
      exact h.ne

private lemma length_remark_le [PathGeometry] (p : πpath x y) :
    (e • α).length (e.path p) ≤ α.length p := by
  obtain ⟨p,rfl,hp⟩ := α.exists_length p
  refine (e • α).length_le (p := p.map e.homeo.continuous) ?_
  intro t u
  rw [dev_remark, dev_remark]
  exact hp t u

lemma length_remark [PathGeometry] (p : πpath x y) :
    (e • α).length (e.path p) = α.length p := by
  refine (α.length_remark_le e p).antisymm ?_
  have h := (e • α).length_remark_le e⁻¹ (e.path p)
  rw [inv_smul_smul, ← Remark.mul_path] at h
  change α.length ((e⁻¹ * e).path p) ≤ _ at h
  rw [inv_mul_cancel, Remark.one_path] at h
  exact h

private lemma d_remark_le [PathGeometry] (x y : B.X) :
    (e • α).d (e x) (e y) ≤ α.d x y := by
  obtain ⟨p,hp⟩ := α.exists_d x y
  rw [← hp, ← α.length_remark e]
  exact (e • α).d_le_length _

lemma d_remark [PathGeometry] (x y : B.X) :
    (e • α).d (e x) (e y) = α.d x y :=
  (α.d_remark_le e x y).antisymm (by simpa using (e • α).d_remark_le e⁻¹ (e x) (e y))

private lemma sys_remark_le [PathGeometry] : (e • α).sys ≤ α.sys := by
  obtain ⟨x,y,p,hp,h⟩ := α.exists_sys
  have k := (e • α).sys_le ((α.saddle_remark e p).mpr hp)
  rwa [ev_remark, h] at k

lemma sys_remark [PathGeometry] : (e • α).sys = α.sys :=
  (α.sys_remark_le e).antisymm (by simpa using (e • α).sys_remark_le e⁻¹)

lemma Close.remark [PathGeometry] {α β : Raw B} {a} (h : α.Close β a) (e : Remark B) :
    (e • α).Close (e • β) a := by
  intro x y p
  rw [← length_remark _ e⁻¹, inv_smul_smul]
  exact h _

lemma vol_remark [AreaGeometry] :
    (e • α).vol = Measure.map e.homeo α.vol := by
  symm
  apply (areaMeasure_iff ..).mp
  constructor
  · exact Measure.isFiniteMeasure_map _ _
  · have : e.homeo ⁻¹' B.marks = B.marks := Set.ext (e.marks_iff)
    rw [e.homeo.measurableEmbedding.map_apply, this, α.areaMeasure.marks]
  intro g hs hg s sub
  let f := e.homeo.transOpenPartialHomeomorph g
  have hf : Primitive α.c f.source f := by
    intro x y p hp
    rw [← α.ev_remark e]
    exact hg _ (by rintro _ ⟨t,rfl⟩; exact hp (mem_range_self t))
  have fm : f.source ⊆ B.marksᶜ :=
    fun _ hx m => hs hx (e.marks m)
  rw [e.homeo.measurableEmbedding.map_apply,
    α.areaMeasure.chart f fm hf (show e.homeo ⁻¹' s ⊆ f.source from fun _ hx => sub hx)]
  change volume ((g ∘ e.homeo) '' _) = _
  rw [image_comp, image_preimage_eq _ e.homeo.surjective]

lemma area_remark [AreaGeometry] : (e • α).area = α.area := by
  simp [area, vol_remark, Measure.real, e.homeo.measurableEmbedding.map_apply]

end remark
end Raw
end Arcs.Surface
end OAI.NumberTheory.Transcendence
