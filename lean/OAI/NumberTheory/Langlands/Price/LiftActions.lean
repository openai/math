module

public import OAI.NumberTheory.Langlands.Price.LiftContraction
public import OAI.NumberTheory.Langlands.Price.Lift

/-!
# Lifts, scaling, and phase reparametrization
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory Filter Topology
open scoped ComplexConjugate

variable {C D E F : TriCat.{0}} {P : Price C} {Q : Price D} {f : C ⥤ D}

namespace Lift

lemma respects_of_zero {T : Lift C E} {S : Lift D F} {g : E ⥤ F}
    (e : TriCat.Exact f) (j : TriCat.Exact g)
    (l : ∀ ⦃W⦄, IsCharge W → T.lin (W ∘ f.obj) = (S.lin W) ∘ g.obj)
    (k : ∀ P : Com C, ∀ Q : Com D, P.1.MapBounded Q.1 f →
      (T.run P).1.MapBounded (S.run Q).1 g ∧
      (P.1.SendsHigh Q.1 f 0 → (T.run P).1.SendsHigh (S.run Q).1 g 0) ∧
      (P.1.SendsLow Q.1 f 0 → (T.run P).1.SendsLow (S.run Q).1 g 0)) :
    T.Respects S f g where
  source := e
  target := j
  lin := l
  mapBounded P Q m := (k P Q m).1
  high P Q d m h := by
    have u := (k P (Com.scale Q 1 d) (m.trans (Q.1.mapBounded_scale one_pos d))).2.1
    rw [S.run_scale Q one_pos d] at u
    simpa only [SendsHigh, sub_zero, Com.scale, scale_high] using u
      (by simpa only [SendsHigh, sub_zero, Com.scale, scale_high] using h)
  low P Q d m h := by
    have u := (k P (Com.scale Q 1 (-d)) (m.trans (Q.1.mapBounded_scale one_pos _))).2.2
    rw [S.run_scale Q one_pos (-d)] at u
    simpa only [SendsLow, add_zero, Com.scale, scale_low, sub_neg_eq_add] using u
      (by simpa only [SendsLow, add_zero, Com.scale, scale_low, sub_neg_eq_add] using h)

/-- Positive scaling and rotation as a lift. -/
def scaling (C : TriCat.{0}) (k α : ℝ) : Lift C C :=
  if h : 0 < k then {
    lin := ((k : ℂ) * ray α) • LinearMap.id
    isCharge := by
      intro W w A X B t
      exact (congrArg _ (w t)).trans (mul_add _ _ _)
    run := fun P => Com.scale P k α
    continuous := by
      apply continuous_iff_continuousAt.mpr
      intro P
      rw [ContinuousAt, tendsto_subtype_rng]
      exact tendsto_scale continuous_subtype_val.continuousAt tendsto_const_nhds tendsto_const_nhds h
    charge := fun P => funext fun X => by
      simp only [LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply, smul_eq_mul]
      exact P.1.scale_Z h α X
  } else Lift.id C

variable {k : ℝ}

lemma scaling_lin (h : 0 < k) (α : ℝ) :
    (scaling C k α).lin = ((k : ℂ) * ray α) • LinearMap.id := by simp [scaling,h]

lemma scaling_run (h : 0 < k) (α : ℝ) (P : Com C) :
    (scaling C k α).run P = Com.scale P k α := by simp [scaling,h]

lemma scaling_one : scaling C 1 0 = Lift.id C := by
  apply Lift.ext
  · rw [scaling_lin one_pos, Complex.ofReal_one, ray_zero, mul_one, one_smul]
    rfl
  · funext P
    rw [scaling_run one_pos]
    exact Subtype.ext P.1.scale_one

lemma scaling_varies {X : Type*} [TopologicalSpace X] {s : Set X} {f α : X → ℝ}
    (c : ContinuousOn f s) (d : ContinuousOn α s) (pos : ∀ x ∈ s, 0 < f x) :
    VariesOn (fun x => scaling C (f x) (α x)) s := by
  let t : Set (X × Com C) := Prod.fst ⁻¹' s
  suffices ContinuousOn (fun x : X × Com C => Com.scale x.2 (f x.1) (α x.1)) t from
    this.congr (fun x hx => scaling_run (pos x.1 hx) _ _)
  have m : Set.MapsTo Prod.fst t s := fun _ h => h
  intro x hx
  rw [ContinuousWithinAt,tendsto_subtype_rng]
  exact tendsto_scale (continuous_subtype_val.comp continuous_snd).continuousWithinAt
    ((c.comp continuous_fst.continuousOn m) _ hx)
    ((d.comp continuous_fst.continuousOn m) _ hx) (pos _ hx)

lemma scaling_respects (h : 0 < k) (α) (e : TriCat.Exact f) :
    (scaling C k α).Respects (scaling D k α) f f := by
  apply respects_of_zero e e
  · intro W _
    rw [scaling_lin h,scaling_lin h]
    rfl
  · intro P Q m
    rw [scaling_run h,scaling_run h]
    have i := (P.1.scale k α).mapBounded_scale (inv_pos.mpr h) (-α)
    rw [scale_inv _ h] at i
    simp only [SendsHigh,SendsLow,sub_zero,add_zero,Com.scale,scale_high,scale_low]
    exact ⟨(i.trans m).trans (Q.1.mapBounded_scale h α),
      fun a _ _ x => a x, fun b _ _ x => b x⟩

end Lift

variable {z : ℂ}

private def shearChar (z : ℂ) (p q : ℝ) :=
  |p-q| ≤ 1/2 ∧
    ∀ w, (0 < turnIm p (w + z * conj w)) ↔ 0 < turnIm q w

private lemma shear_char (hz : ‖z‖ < 1) (p : ℝ) : ∃ q, shearChar z p q := by
  let u := conj (ray (-p) * z)
  let v := ray (-p) - u
  have a : 0 < turnRe (-p) v := by
    rw [turnRe_sub, turnRe_ray,sub_self,mul_zero,Real.cos_zero,sub_pos]
    exact ((le_abs_self _).trans (abs_turnRe_le _ _)).trans_lt (by simpa [u])
  have n := a.trans_le ((le_abs_self _).trans (abs_turnRe_le ..))
  obtain ⟨t,⟨l,h⟩,r⟩ := exists_onRay_of_turnIm_nonneg (p := -p - 1/2)
    (z := v) (by rw [turnIm_sub_half]; exact a.le)
  refine ⟨-t, abs_le.mpr ⟨by linarith, by linarith⟩, fun w => ?_⟩
  have e : turnIm p (w + z * conj w) = (v*w).im := by
    have e' : ray (-p) * (w + z * conj w) = ray (-p) * w + conj (u*w) := by
      rw [map_mul,mul_add,← mul_assoc]
      simp [u]
    rw [turnIm,e',Complex.add_im,Complex.conj_im,← sub_eq_add_neg,sub_mul,Complex.sub_im]
  rw [e,r.eq,mul_assoc,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,add_zero,mul_pos_iff_of_pos_left n,turnIm,neg_neg]

namespace Com

variable [Deformation]

private lemma shear_high (P : Com C) (hz : ‖z‖ < 1) {p q} (e : shearChar z p q) (X) :
    (shear P z).1.High p X ↔ P.1.High q X := by
  obtain ⟨d,w,i⟩ := P.shear_disp hz
  have h := i.symm.trans (P.1.disp_scale 1 (p-q))
  have t X : 0 < turnIm p ((shear P z).1.Z X) ↔ 0 < turnIm p ((P.1.scale 1 (p-q)).Z X) := by
    rw [shear_charge _ hz, scale_Z _ one_pos,Complex.ofReal_one,one_mul,
      turnIm_ray_mul,sub_sub_cancel]
    exact e.2 _
  rw [h.same_cut (by linarith [e.1]) t,scale_high,sub_sub_cancel]

lemma shear_sendsHigh (P : Com C) (Q : Com D) (hz : ‖z‖ < 1) :
    P.1.SendsHigh Q.1 f 0 → (shear P z).1.SendsHigh (shear Q z).1 f 0 := by
  simp only [SendsHigh, sub_zero]
  intro h p X
  obtain ⟨q,e⟩ := shear_char hz p
  rw [shear_high P hz e,shear_high Q hz e]
  exact fun x => h x

lemma shear_sendsLow (P : Com C) (Q : Com D) (hz : ‖z‖ < 1) :
    P.1.SendsLow Q.1 f 0 → (shear P z).1.SendsLow (shear Q z).1 f 0 := by
  simp only [SendsLow, add_zero]
  intro h p X
  obtain ⟨q,e⟩ := shear_char hz p
  rw [low_congr (shear_high P hz e),low_congr (shear_high Q hz e)]
  exact fun x => h x

lemma shear_mapBounded (P : Com C) (Q : Com D) (hz : ‖z‖ < 1) (h : P.1.MapBounded Q.1 f) :
    (shear P z).1.MapBounded (shear Q z).1 f := by
  apply MapBounded.propagate (convex_ball (0:ℂ) 1).isPreconnected
    (continuous_subtype_val.comp_continuousOn P.continuousOn_shear)
    (continuous_subtype_val.comp_continuousOn Q.continuousOn_shear)
    (Metric.mem_ball_self (by norm_num)) _ (by simpa [Metric.mem_ball])
  simpa [shear_zero] using h

end Com

end OAI.NumberTheory.Langlands.Price
