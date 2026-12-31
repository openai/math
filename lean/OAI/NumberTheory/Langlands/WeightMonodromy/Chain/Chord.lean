module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Bench.Board
public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Job.Cross
import OAI.NumberTheory.Langlands.CAT0Basic
import OAI.NumberTheory.Langlands.EntropyGeoMetric

/-!
# Optical geometry of the deformation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Chain

open MeasureTheory Analysis.Langlands.Square MT Set
open _root_.Filter EN

variable {B : Bank} {p : ℕ} [Fact p.Prime] {O : Optic B p .zoom} {J : Job}
  {D : Bend J}

namespace Bench

variable (w : Bench O J) {f g h : Image} {t : ℝ} {s : Set Angle} {R : ℝ}

lemma wrap_add (hR : 0 ≤ R) (hf : Scoped J s f) :
    w.wrap s R f = f + rect sᶜ w.band R := by
  ext x
  rw [wrap, Pi.sup_apply, Pi.add_apply]
  by_cases hx : x.1 ∈ s
  · rw [rect,indicator_of_notMem
      (show x ∉ sᶜ ×ˢ w.band from fun h => h.1 hx),
      sup_eq_left.mpr (hf.nonneg x),add_zero]
  · have hn : 0 ≤ rect sᶜ w.band R x := indicator_nonneg (fun _ _ => hR) x
    rw [hf.van hx,sup_eq_right.mpr hn,zero_add]

variable [O.OK]

lemma distance (hf : Mask f w.band) (hg : Mask g w.band) :
    dist (w.probe f) (w.probe g) ^ 2 = ∫ x, (f x - g x)^2 ∂rays := by
  rw [probe,probe,(O.laws.glass_plain w.A).dist_sq (fit_mask hf w.narrow)
    (fit_mask hg w.narrow) (fit_mask (hf.sup hg) w.narrow),Nat.cast_one,one_mul]

private lemma distance_ratio (hf : Mask f w.band) (hg : Mask g w.band)
    (hh : Mask h w.band)
    (ht : 0 ≤ t) (he : ∀ x, h x - f x = t * (g x - f x)) :
    dist (w.probe h) (w.probe f) = t * dist (w.probe g) (w.probe f) := by
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg ht dist_nonneg)).mp
  rw [mul_pow,w.distance hh hf,w.distance hg hf]
  simp only [he,mul_pow, integral_const_mul]

lemma chord (hf : Mask f w.band) (hg : Mask g w.band)
    (hh : Mask h w.band)
    (ht : t ∈ Icc 0 1) (he : h = (1 - t) • f + t • g) :
    (w.probe h).state = interp (w.probe f).state (w.probe g).state t := by
  apply eq_interp ht.1 ht.2
  · rw [dist_comm (w.probe f).state]
    exact (w.distance_ratio hf hg hh ht.1
      (by intro x; rw [he]; simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring)).le
  · exact (w.distance_ratio hg hf hh (sub_nonneg.mpr ht.2)
      (by intro x; rw [he]; simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring)).le

lemma chord_wrap (hR : 0 ≤ R) (hs : MeasurableSet s)
    (hf : Scoped J s f) (hg : Scoped J s g) (hh : Scoped J s h)
    (ht : t ∈ Icc 0 1) (he : h = (1 - t) • f + t • g) :
    (w.probe (w.wrap s R h)).state =
      interp (w.probe (w.wrap s R f)).state (w.probe (w.wrap s R g)).state t := by
  refine w.chord (w.mask_wrap hR hs hf) (w.mask_wrap hR hs hg) (w.mask_wrap hR hs hh) ht ?_
  rw [w.wrap_add hR hh,w.wrap_add hR hf,w.wrap_add hR hg,he]
  ext
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma le_translate (hf : Mask f w.band) (hg : Mask g w.band)
    (ht : 0 ≤ t) (he : ∀ x, g x ≤ f x + t) :
    w.probe g ≤ (w.probe f).translate t := by
  have hn : ∀ᵐ x ∂rays, 0 ≤ peel t g x :=
    Eventually.of_forall (fun _ => le_max_right ..)
  have hm : AEMeasurable (peel t g) rays :=
    (hg.reg.aestronglyMeasurable.aemeasurable.sub aemeasurable_const).sup aemeasurable_const
  have hle : peel t g ≤ᵐ[rays] f :=
    hf.nonneg.mono (fun x h => max_le (sub_le_iff_le_add.mpr (he x)) h)
  have gl := O.laws.glass_plain w.A
  have hr := ((gl.peel_iff (fit_mask hg w.narrow) ht) (w.probe f).state id).mp
    (gl.mono (fit_mask (hf.of_le hm hn hle) w.narrow) (fit_mask hf w.narrow) hle)
  exact hr.2

end Bench

namespace Bend.Valid

lemma uA (h : D.Valid) : Scoped J J.anchor D.uA :=
  h.chordA.symm ▸ (J.initial_scoped.smul (sub_nonneg.mpr h.time.2)).add (h.zA.smul h.time.1)

lemma uB (h : D.Valid) : Scoped J J.drive D.uB :=
  h.chordB.symm ▸ h.zB.smul h.time.1

lemma vB (h : D.Valid) : Scoped J J.drive D.vB :=
  h.uB.add J.boost_scoped

lemma uout (h : D.Valid) : Scoped J J.home D.uout :=
  (J.demand_scoped.smul (sub_nonneg.mpr h.time.2)).add (h.zout.smul h.time.1)

variable [O.OK] (h : D.Valid) (w : Bench O J) {R : ℝ}
include h

lemma chord_out :
    (w.probe D.uout).state =
      interp (w.probe J.demand).state (w.probe D.zout).state D.τ :=
  w.chord (w.mask J.demand_scoped) (w.mask h.zout) (w.mask h.uout) h.time rfl

lemma chord_both (hR : 0 ≤ R) :
    (w.both R D.uA D.uB).state =
      interp (w.both R J.initial 0).state (w.both R D.zA D.zB).state D.τ := by
  simp only [Bench.both,Em.state_pair]
  rw [w.chord_wrap hR J.anchor_sec.meas J.initial_scoped h.zA h.uA h.time h.chordA,
    w.chord_wrap hR J.drive_sec.meas scoped_zero h.zB h.uB h.time (by rw [smul_zero,zero_add,h.chordB])]
  exact (interp_tens ..).symm

lemma boost_order (hR : 0 ≤ R) :
    w.both R D.uA D.vB ≤ (w.both R D.uA D.uB).translate J.b := by
  have ha := w.mask_wrap hR J.anchor_sec.meas h.uA
  rw [Bench.both,Bench.both,← Em.pair_translate]
  refine Em.pair_mono (w.le_translate ha ha J.bpos.le (fun _ => le_add_of_nonneg_right J.bpos.le))
    (w.le_translate (w.mask_wrap hR J.drive_sec.meas h.uB)
      (w.mask_wrap hR J.drive_sec.meas h.vB) J.bpos.le ?_)
  intro x
  have hb : J.boost x ≤ J.b :=
    indicator_le_self' (f := fun _ => J.b) (fun _ _ => J.bpos.le) x
  rw [w.wrap_add hR h.vB,w.wrap_add hR h.uB,Bend.vB]
  simp only [Pi.add_apply]
  linarith

lemma boost_dist (hR : 0 ≤ R) :
    dist (w.both R D.uA D.vB) (w.both R D.uA D.uB)^2 ≤ (1 + J.ε) * J.unit := by
  rw [Bench.both,Bench.both,Em.dist_pair_sq,dist_self,zero_pow (by norm_num),zero_add,
    w.distance (w.mask_wrap hR J.drive_sec.meas h.vB) (w.mask_wrap hR J.drive_sec.meas h.uB),
    w.wrap_add hR h.vB,w.wrap_add hR h.uB,Bend.vB]
  simp only [Pi.add_apply,add_sub_add_right_eq_sub,add_sub_cancel_left,Job.boost,Job.boxB,rect_sq]
  rw [integral_rect (I := J.band _) J.drive_sec.meas measurableSet_Ioo,J.band_length]
  have hc : ω.real J.drive ≤ (1 + J.ε) * J.V := by
    have he : Template.drift J.X ≤ J.ε := J.big.ip_le (by omega)
    have hh : ω.real J.drive - J.V ≤ J.ε * J.V :=
      (abs_le.mp J.ht.mass_drive).2.trans (mul_le_mul_of_nonneg_right he J.Vpos.le)
    linarith
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc J.Wpos.le) (sq_nonneg _)).trans_eq
      (by rw [Job.unit,Job.area]; ring)

lemma pad_dist : dist (w.probe D.plus) (w.probe D.pad) ^ 2 ≤ J.unit := by
  have hs := J.home_sec.meas
  have hn : Narrow J.W (J.band 1) := by
    rw [Job.band]
    exact ⟨_, Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (by linarith))⟩
  rw [w.distance (w.mask h.plus) (w.mask h.pad)]
  refine (integral_mono_of_nonneg (Eventually.of_forall (fun _ => sq_nonneg _))
    (integrable_rect (I := J.band 1) hs measurableSet_Ioo hn (J.b ^ 2)) ?_).trans_eq ?_
  · exact Eventually.of_forall (fun x => by
      rw [← rect_sq]
      exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (h.gain x) 2))
  · rw [integral_rect (I := J.band 1) hs measurableSet_Ioo,J.band_length,mul_comm]; rfl

end Bend.Valid

namespace Bench

variable (w : Bench O J) {R : ℝ} [B.OK] [O.OK] [EmCore B.geo]

lemma cap_wrap {s} {f} (hs : MeasurableSet s) (hR : 0 ≤ R)
    (hf : Scoped J s f)
    (hint : Integrable f rays) (hsq : Integrable (fun x => f x ^ 2) rays)
    (δ) :
    cap δ (w.probe (w.wrap s R f)) = cap δ (w.probe f) + cap δ (B.screen w.field sᶜ R) := by
  rw [← w.probe_rear hR hs]
  simp only [probe]
  rw [plain_cap O (fit_mask (w.mask_wrap hR hs hf) w.narrow), plain_cap O (w.fit hf),
    plain_cap O (fit_mask (w.mask_rear hR hs) w.narrow)]
  have he (x) : w.wrap s R f x ^ 2 = f x ^ 2 + rect sᶜ w.band (R^2) x := by
    rw [w.wrap_add hR hf,Pi.add_apply,← rect_sq]
    by_cases hx : x.1 ∈ s
    · rw [rect, indicator_of_notMem
        (show x ∉ sᶜ ×ˢ w.band from fun h => h.1 hx)]
      ring
    · rw [hf.van hx]
      ring
  have hi (c) : Integrable (rect sᶜ w.band c) rays :=
    integrable_rect hs.compl measurableSet_Icc w.narrow _
  simp only [he,rect_sq]
  rw [w.wrap_add hR hf,integral_add' hint (hi _),integral_add hsq (hi _)]
  ring

private lemma cap_pair {G : Geo finiteKit} {A C : AL}
    (x : Em G A) (y : Em G C) (δ) :
    cap δ (x.pair y) = cap δ x + cap δ y := by
  have h : dist (x.pair y).state 0 ^ 2 =
      dist x.state 0 ^ 2 + dist y.state 0 ^ 2 := by
    have ht := dist_tens_sq x.state y.state 0 0
    rw [zero_tens_zero] at ht
    exact ht
  unfold cap cost
  rw [h,Em.lon_pair]
  ring

lemma cap_initial (hR : 0 ≤ R) :
    cap J.δ (w.both R J.initial 0) - base B w.board R J.δ = cap J.δ (w.probe J.initial) := by
  have hi (c) : Integrable (rect J.anchor (J.band J.α) c) rays :=
    integrable_rect J.anchor_sec.meas measurableSet_Ioo
      (d := J.W) ⟨_,Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (by linarith))⟩ _
  have hs : Integrable (fun x => J.initial x ^ 2) rays := by
    simp only [Job.initial,Job.boxA,rect_sq]
    exact hi _
  rw [both,cap_pair,w.base_eq,w.cap_wrap J.anchor_sec.meas hR J.initial_scoped (hi _) hs,
    w.cap_wrap J.drive_sec.meas hR scoped_zero (integrable_zero _ _ _) (by simp),
    w.probe_zero,cap_anchor_zero,rearX,rearY]
  ring

end Bench
end OAI.NumberTheory.Langlands.WeightMonodromy.Chain
