module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Construct
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.RayAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.PictureAPI
public import OAI.NumberTheory.Langlands.EN.Metric
public import OAI.NumberTheory.Langlands.EN.UltraAPI

import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Ang.AngleBank
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Zoom
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Shade

/-!
# From thread input to bank; zooming banks
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

open EN Analysis.Langlands.Square Thread Filter _root_.MeasureTheory

section

variable [PictureAPI] {K : Type} [Field K] {T : Thermal K}
    {G : Geo finiteKit} (C : Input T G)

private lemma lens_const (X : L) (t : ℝ) :
    C.lens X (fun _ => t) = anchor G X t := by
  have hy : T.Fresh 2 (fun _ (_ : Empty) (_ : X) => 0) := fun _ _ => .empty
  have h : warm (C.lens X (fun _ => 0)) t = C.lens X (fun _ => 0 + t) :=
    C.pictureLaw.warm_picture X (.const _) hy (fun i => i.elim) _
  rw [show (fun _ : Angle => (0:ℝ)) = 0 from rfl,C.pictureLaw.lens_zero,zero_add] at h
  exact h.symm

variable [RayAPI]

private lemma exists_seed (A : AL) (p : Profile) :
    ∃ x : Em G A, IsTap p → x.state = C.lens A.lab p := by
  by_cases hp : IsTap p
  · refine ⟨⟨C.lens A.lab p, ?_, RayAPI.lens C hp hp .rfl A⟩,fun _ => rfl⟩
    obtain ⟨b,hb,h⟩ := ae_le_of_memLp_top hp.reg
    refine ⟨-b,b,(neg_nonpos.mpr hb).trans hb,?_,?_⟩
    · have k := RayAPI.lens C hp (.const (-b)) (h.mono fun _ i => (abs_le.mp i).1) A
      rw [lens_const] at k
      exact k
    · have k := RayAPI.lens C (.const b) hp (h.mono fun _ i => (abs_le.mp i).2) A
      rw [lens_const] at k
      exact k
  · exact ⟨0, fun i => (hp i).elim⟩

private lemma seed_ok [EmMetricTheorem] [Control G] [Split G] :
    SeedBankLaw C (makeBank C).shade := by
  choose f hf using exists_seed C
  apply seedShade_spec
  refine (Ang.extend_bank f C.pictureLaw.rate ?_ ?_ ?_ ?_ ?_).elim ?_
  · intro A c
    apply Em.ext
    rw [hf _ _ (.const _), lens_const]
    rfl
  · intro A p q hp hq
    rw [← Em.dist_state,hf _ _ hp,hf _ _ hq]
    have hy : T.Fresh 2 (fun _ (_ : Empty) (_ : A.lab) => 0) := fun _ _ => .empty
    have e := C.pictureLaw.metric A.lab hy hp hq (g := 0) (g' := 0) (fun i => i.elim)
    rw [Fintype.sum_empty,add_zero] at e
    exact e
  · intro A p q hp hq h
    rw [Em.le_def,hf _ _ hp,hf _ _ hq]
    exact RayAPI.lens C hq hp (.of_forall h) A
  · intro A D p hp g
    unfold Sees Emit
    rw [hf _ _ hp,hf _ _ hp, ← C.pictureLaw.lens_prod _ _ hp]
    exact C.pictureLaw.lens_gate _ hp
  · intro A D p hp g
    rw [hf _ _ hp,hf _ _ hp]
    exact C.pictureLaw.lens_gate g hp
  · rintro S ⟨hs,h⟩
    exact ⟨S,hs,fun A p hp => by rw [h _ _ hp,hf _ _ hp]⟩

end


section

variable (B : Bank) [B.OK] (Z : Zoom B.geo)

private lemma series_shade_cool (A : AL) {p} (hp : Reg p) :
    Series Z (fun i => B.shade A (Zoom.t i • p)) ((zoomBank B Z).shade A p) ∧
    ((zoomBank B Z).shade A p).state = Z.cool (B.shade A p).state := by
  have u : UniformSeries (fun i => B.shade A (Zoom.t i • p)) := by
    obtain ⟨b,hb,h⟩ := ae_le_of_memLp_top hp
    refine ⟨-b,b,(neg_nonpos.mpr hb).trans hb,.of_forall fun i => ?_⟩
    exact ⟨B.c_le_shade A (hp.const_smul _) (h.mono fun _ j =>
      mul_le_mul_of_nonneg_left (abs_le.mp j).1 (Zoom.t_pos i).le),
      B.shade_le_c A (hp.const_smul _) (h.mono fun _ j =>
        mul_le_mul_of_nonneg_left (abs_le.mp j).2 (Zoom.t_pos i).le)⟩
  obtain ⟨P,k,h⟩ := u.make (GeoUL.RepAt.congr (Z.cool_rep (B.shade A p).state)
    (.of_forall fun i => by
      rw [← B.interp_zero_shade A hp (Zoom.t_pos i).le (zoom_le_one i), Em.state_interp]
      rfl))
  have e := zoomShade_spec B Z A p ⟨P,h⟩
  exact ⟨(Em.ext (h.trans e.symm)) ▸ k,e⟩

public lemma series_shade (A : AL) {p} (hp : Reg p) :
    Series Z (fun i => B.shade A (Zoom.t i • p)) ((zoomBank B Z).shade A p) :=
  (series_shade_cool B Z A hp).1

private lemma zoom_ok [UltraResults] : (zoomBank B Z).OK := by
  refine ⟨Z.ul.control, Z.ul.split, fun X => (Z.rate X).trans (B.physical X),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A t
    exact (series_shade B Z A (reg_const t)).eq (series_c Z A t)
      (.of_forall fun _ => B.shade_const A _)
  · intro A p q hp hq h
    apply (series_shade B Z A hp).le (series_shade B Z A hq)
    exact .of_forall fun i => B.shade_mono A (hp.const_smul _) (hq.const_smul _)
      (h.mono fun _ j => mul_le_mul_of_nonneg_left j (Zoom.t_pos i).le)
  · intro A p hp
    apply zoom_lon (series_shade B Z A hp).rep
    refine .of_forall fun i => ?_
    rw [B.lon_shade A (hp.const_smul _)]
    simp_rw [Pi.smul_apply,smul_eq_mul,integral_const_mul]
    ring
  · intro A p q hp hq
    apply zoom_dist_sq (series_shade B Z A hp).rep (series_shade B Z A hq).rep
    refine .of_forall fun i => ?_
    rw [Em.dist_state,B.dist_shade A (hp.const_smul _) (hq.const_smul _)]
    simp_rw [Pi.smul_apply,smul_eq_mul,← mul_sub,mul_pow,integral_const_mul]
    ring
  · intro A C p hp
    rw [(series_shade_cool B Z _ hp).2,(series_shade_cool B Z _ hp).2,
      (series_shade_cool B Z _ hp).2,B.shade_prod A C hp]
    exact Z.cool.map_tens ..
  · intro A C p hp f
    exact (series_shade B Z C hp).sees (series_shade B Z A hp).rep
      (.of_forall fun _ => B.shade_additive A C (hp.const_smul _) f)
  · intro A C p hp e
    rw [(series_shade_cool B Z _ hp.reg).2,(series_shade_cool B Z _ hp.reg).2]
    exact (Z.cool.map_push e (B.shade A p).state).symm.trans
      (congrArg (Z.cool.app (A := C.lab)) (B.push_shade A C hp e))

end

public theorem inputProof [EmMetricTheorem] [PictureAPI] [RayAPI] [UltraResults] :
    InputAPI where
  seed C := seed_ok C
  zoom_ok B _ Z := zoom_ok B Z
  zoom_shade B _ Z A _ hp := (series_shade_cool B Z A hp).2

end OAI.NumberTheory.Langlands.WeightMonodromy.MT

