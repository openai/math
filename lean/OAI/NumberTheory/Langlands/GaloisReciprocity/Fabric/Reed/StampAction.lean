module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.StampOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Pattern

/-!
# Axis actions on stamps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac
open ArithmeticIntersections FundamentalCurve

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {A : T.Atlas}
  [A.Valid] (r : Reed A) {X : B.R.N}

open Filter
open scoped Topology

variable [HaveDiagLength] [B.Valid] [T.Valid] [SecondCountableTopology T.K]

theorem image_const {w : NNReal} {p : Profile T.K} (h : p.mass ≤ w) (x : (duo T).pred X) :
    (T.const r.y).mem (r.image w p x) := by
  rw [image, arc, T.mem_const]
  intro z
  rw [(T.actAt _ _).app_map, T.mem_const.mp (r.laws.const h x) z]

theorem act_image (z : T.Z) {w : NNReal} {p : Profile T.K} (h : p.mass ≤ w)
    (x : (duo T).pred X) :
    T.actAt r.x z (r.image w p x) = r.image w (p.right z) (T.actAt r.x z x) := by
  rw [Tower.actAt_eq, image, image, arc, (T.act _).app_map,
    r.laws.act (T.here_ne r.ne.symm z) h, T.here_self]

private theorem eventually_pattern_const (z : T.Z) (s : Motif T X) :
    ∀ᶠ w in atTop, T.actAt r.y z (r.pattern w s) = r.pattern w s := by
  induction s with
  | red p d =>
    filter_upwards [eventually_ge_atTop p.mass.toNNReal] with w h
    exact T.mem_const.mp (r.image_const (Real.toNNReal_le_iff_le_coe.mp h) d) z
  | join _ _ h k =>
    filter_upwards [h,k] with w h k
    rw [pattern_join, (T.actAt _ _).app_sup, h, k]
  | meet _ _ h k =>
    filter_upwards [h,k] with w h k
    rw [pattern_meet, (T.actAt _ _).app_inf, h, k]

abbrev slide (z : T.Z) (s : Motif T X) : Motif T X :=
  s.map (fun p => p.right z) (fun x => T.actAt r.x z x)

private theorem eventually_act_pattern (z : T.Z) (s : Motif T X) :
    ∀ᶠ w in atTop, T.actAt r.x z (r.pattern w s) = r.pattern w (r.slide z s) := by
  unfold slide
  induction s with
  | red p d =>
    filter_upwards [eventually_ge_atTop p.mass.toNNReal] with w h
    exact r.act_image z (Real.toNNReal_le_iff_le_coe.mp h) d
  | join _ _ h k =>
    filter_upwards [h,k] with w h k
    rw [Stencil.map, pattern_join, pattern_join, (T.actAt _ _).app_sup, h, k]
  | meet _ _ h k =>
    filter_upwards [h,k] with w h k
    rw [Stencil.map, pattern_meet, pattern_meet, (T.actAt _ _).app_inf, h, k]

variable [r.M.R.IsDense] [r.M.R.FormComplete] [r.Stamped]

omit [HaveDiagLength] [B.Valid] [T.Valid] [SecondCountableTopology T.K] in
theorem stamp_pan_transfer (e : (duo T).Emb (duo T)) {s t : Motif T X}
    (h : ∀ᶠ w in atTop, e (r.pattern w s) = r.pattern w t) (w : NNReal) :
    e (r.stamp w (r.pan s)) = r.stamp w (r.pan t) := by
  obtain ⟨v,k,g,hs,ht⟩ := ((eventually_ge_atTop w).and
    (h.and ((r.eventually_stamp_pan s).and (r.eventually_stamp_pan t)))).exists
  let i := Classical.arbitrary Nat.Primes
  rw [← r.stamped.rad k i (r.woven_pan s), ← r.stamped.rad k i (r.woven_pan t),
    hs, ht, e.app_pre, g]

omit [HaveDiagLength] [B.Valid] [T.Valid] [SecondCountableTopology T.K]
  [r.M.R.IsDense] [r.M.R.FormComplete] [r.Stamped] [A.Valid] in
private theorem continuous_emb (e : (duo T).Emb (duo T)) :
    Continuous (fun x : (duo T).pred X => e x) :=
  (isometry_iff_dist_eq.mpr (e.dist_app)).continuous

theorem stamp_const (w : NNReal) {x : r.Pan X} (hx : r.Woven x) :
    (T.const r.y).mem (r.stamp w x) := by
  obtain ⟨s,a⟩ := hx.approx
  have b := r.tendsto_stamp w a (.of_forall fun n => r.woven_pan _)
  rw [T.mem_const]
  intro z
  have c := ((continuous_emb (T.actAt r.y z)).tendsto _).comp b
  exact tendsto_nhds_unique
    (c.congr' (.of_forall fun n => r.stamp_pan_transfer _ (r.eventually_pattern_const z (s n)) w))
    b

theorem act_stamp_pan (w : NNReal) (z : T.Z) (s : Motif T X) :
    T.actAt r.x z (r.stamp w (r.pan s)) = r.stamp w (r.pan (r.slide z s)) :=
  r.stamp_pan_transfer _ (r.eventually_act_pattern z s) w

omit [HaveDiagLength] [B.Valid] [T.Valid] [SecondCountableTopology T.K] in
theorem eventually_gap_stamp_pan (s t : Motif T X) :
    ∀ᶠ w in atTop, gap (r.stamp w (r.pan s)) (r.stamp w (r.pan t)) =
      gap (r.pan s) (r.pan t) := by
  filter_upwards [eventually_ge_atTop (s.extent ⊔ t.extent).mass.toNNReal] with w h
  exact r.gap_stamp (Real.toNNReal_le_iff_le_coe.mp h)
    ((r.fits_pan s).mono le_sup_left) ((r.fits_pan t).mono le_sup_right)

theorem gap_pan_slide (z : T.Z) (s t : Motif T X) :
    gap (r.pan (r.slide z s)) (r.pan (r.slide z t)) = gap (r.pan s) (r.pan t) := by
  obtain ⟨w,h,k⟩ := ((r.eventually_gap_stamp_pan s t).and
    (r.eventually_gap_stamp_pan (r.slide z s) (r.slide z t))).exists
  rw [← k, ← r.act_stamp_pan, ← r.act_stamp_pan, (T.actAt r.x z).gap_app, h]

theorem fits_pan_slide (z : T.Z) {s : Motif T X} {p} (h : r.Fits p (r.pan s)) :
    r.Fits (p.right z) (r.pan (r.slide z s)) := by
  refine ⟨r.woven_pan _,gap_nonpos.mp ?_⟩
  have e := r.gap_pan_slide z (.red p ⊥) s
  rw [slide, Stencil.map, pan_red, pan_red, (T.actAt _ _).app_bot, r.red_bot, r.red_bot] at e
  rw [e]
  exact gap_nonpos.mpr h.le

theorem exists_shift (z : T.Z) {x : r.Pan X} {p} (h : r.Fits p x) :
    ∃ y, r.Fits (p.right z) y ∧
      ∀ w : NNReal, T.actAt r.x z (r.stamp w x) = r.stamp w y := by
  obtain ⟨s,hs,a⟩ := h.approx
  have hc : CauchySeq (fun n => r.pan (r.slide z (s n))) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp a.cauchySeq ε hε
    refine ⟨N,fun i hi j hj => ?_⟩
    rw [dist_eq_rdist, rdist, gap_pan_slide, gap_pan_slide, ← rdist, ← dist_eq_rdist]
    exact hN i hi j hj
  obtain ⟨y,b⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨y,(r.isClosed_fits _).mem_of_tendsto b
    (.of_forall fun n => r.fits_pan_slide z (hs n)), fun w => ?_⟩
  have u := ((continuous_emb (T.actAt r.x z)).tendsto _).comp
    (r.tendsto_stamp w a (.of_forall fun n => r.woven_pan _))
  exact tendsto_nhds_unique
    (u.congr' (.of_forall fun n => r.act_stamp_pan w z (s n)))
    (r.tendsto_stamp w b (.of_forall fun n => r.woven_pan _))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
