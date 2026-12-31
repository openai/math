module

public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Tangent
public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Ski
import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Manna

/-!
Proof of the tangent estimate. Same idea as in Mine.upper (but here no
point stamp inputs).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Filigree

section
variable {α : Type*} [Lattice α] [OrderBot α] [Ranked α] [Lowers α]

lemma clip_lower_price (z : α) {d r : ℝ} (pd : 0 ≤ d) (pr : 0 < r) :
    clip (lower r z) ⊥ d ≤ d * (clip z ⊥ r / r) := by
  have h := clip_div_anti z ⊥ pr (le_add_of_nonneg_left pd)
  rw [div_le_div_iff₀ (add_pos_of_nonneg_of_pos pd pr) pr, clip_rank, clip_rank] at h
  rw [clip_rank, clip_rank, ← Lowers.lower_add pd pr.le, ← mul_div_assoc, le_div_iff₀ pr]
  linarith

end

open Filter _root_.Topology
open Supply KH

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {B : Backdrop} {o : Outpost B} {l : S.Scope o.p}
  {g : Rise l Unit} {a : District g}
  {M : Type} {s : Coffer g M}
  {w : Dose o l} {j : ℕ} {t : Trip w g j}
  {b L : ℝ} {E : Set (Bill a)}
  [BeaconAPI.{0}] [Wall.MatchAPI]

section

variable [w.U.CI]

/-- Every finite depth: clipped length (per width) has upper bound the rent. -/
theorem Mine.clipnorm (h : Mine t a s E b L)
    (hb : 0 < b) (dp : deep E) (cnt : Fluid a)
    (c : Bill a) {d : ℝ} (pd : 0 ≤ d) :
    clip (t.delta c b) ⊥ d ≤ d * a.rent w.hue b := by
  apply ge_of_tendsto ((price_deriv cnt w.hue b).tendsto_slope_zero_right.const_mul d)
  filter_upwards [Ioo_mem_nhdsGT hb] with δ δb
  simp only [smul_eq_mul, ← div_eq_inv_mul]
  have lim : Tendsto (fun r => (a.price w.hue (b+δ) - a.price w.hue b) / r)
      (𝓝[<] δ) (𝓝 ((a.price w.hue (b+δ) - a.price w.hue b) / δ)) :=
    tendsto_const_nhds.div nhdsWithin_le_nhds δb.1.ne'
  apply ge_of_tendsto (lim.const_mul d)
  filter_upwards [Ioo_mem_nhdsLT δb.1] with r hr
  have lt : b < b+δ-r := by linarith [hr.2]
  obtain ⟨D,event⟩ := eventually_atTop.mp (h.toSounding.up hb.le lt hr.1.le)
  obtain ⟨e,em,deep⟩ := dp (max D c.D)
  have rebate := event _ ((le_max_left ..).trans deep.le) e rfl
  rw [sub_add_cancel] at rebate
  have pr : 0 < r * e.D := mul_pos hr.1 e.dp
  refine le_trans (clip_mono_left ((h.toSounding.mono
    ((le_max_right ..).trans deep.le) hb.le le_rfl).trans rebate) ..) ?_
  refine (clip_lower_price _ pd pr).trans (mul_le_mul_of_nonneg_left ?_ pd)

  rw [← mul_div_mul_right (a.price w.hue (b+δ) - a.price w.hue b) r e.dp.ne']
  refine div_le_div_of_nonneg_right ?_ pr.le
  rw [clip_rank, mul_comm (_ - _) e.D, mul_sub,
    ← h.price e em (b+δ) ⟨(add_pos hb δb.1).le,by linarith [δb.2]⟩,
    ← h.price e em b ⟨hb.le,by linarith⟩]
  exact sub_le_sub le_rfl (rk_mono rebate)

omit [BeaconAPI] [Wall.MatchAPI] [w.U.CI] in
theorem Mine.shrink (h : Mine t a s E b L) {x} (le : x ≤ b) :
    Mine t a s E x L :=
  ⟨h.toSounding, h.steady,
    fun e m y hy => h.price e m y ⟨hy.1,by linarith [hy.2]⟩⟩

open Set

omit [GenericKit] [VelocityKit] [Serre.Available] [BeaconAPI] [Wall.MatchAPI] in
private lemma integrate {a b : ℝ} {f B R : ℝ → ℝ}
    (start : f a ≤ B a) (der : ∀ x, HasDerivAt B (R x) x)
    (cnt : Continuous R) (mf : Monotone f)
    (step : ∀ x ∈ Ico a b, ∀ y, x < y → f y - f x ≤ R x * (y-x)) :
    ∀ x ∈ Icc a b, f x ≤ B x := by
  have cf : ContinuousOn f (Icc a b) := by
    obtain ⟨k,hk⟩ := (isCompact_Icc (a := a) (b := b)).bddAbove_image cnt.continuousOn
    have lip {x y} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (lt : x < y) :
        dist (f y) (f x) ≤ k.toNNReal * dist y x := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (mf lt.le)), Real.dist_eq,
        abs_of_pos (sub_pos.mpr lt)]
      exact (step _ ⟨hx.1,lt.trans_le hy.2⟩ y lt).trans
        (mul_le_mul_of_nonneg_right ((hk ⟨_,hx,rfl⟩).trans (Real.le_coe_toNNReal _))
        (sub_nonneg.mpr lt.le))
    refine LipschitzOnWith.continuousOn
      (LipschitzOnWith.of_dist_le_mul (K := k.toNNReal) ?_)

    intro x hx y hy
    rcases lt_trichotomy y x with l|rfl|l
    · exact lip hy hx l
    · simp
    · rw [dist_comm, dist_comm x]
      exact lip hx hy l
  intro x hx
  refine image_le_of_liminf_slope_right_le_deriv_boundary cf start
    (fun y _ => (der _).continuousAt.continuousWithinAt)
    (fun y _ => (der _).hasDerivWithinAt) ?_ hx
  intro y hy r hr
  refine (eventually_mem_nhdsWithin.mono ?_).frequently
  intro z l
  rw [slope_def_field]
  exact lt_of_le_of_lt ((div_le_iff₀ (sub_pos.mpr l)).mpr (step y hy z l)) hr


/-- Exact lowering formula on each coupon in the priced depth sequence. -/
theorem Mine.lowering (h : Mine t a s E b L)
    (dp : deep E) (cnt : Fluid a)
    {e : Bill a} (he : e ∈ E) {r} (hr : r ∈ Icc 0 b) :
    lower (r*e.D) (t.delta e b) = t.delta e (b-r) := by
  have rebate {x} (hx : x ∈ Icc 0 b) :
      lower (x*e.D) (t.delta e b) ≤ t.delta e (b-x) := by
    simpa using h.toSounding.down e (sub_nonneg.mpr hx.2) hx.1
  have hb : 0 ≤ b := hr.1.trans hr.2
  have upper : clip (t.delta e b) ⊥ (r*e.D) ≤
      e.D * (a.price w.hue b - a.price w.hue (b-r)) := by
    refine integrate (f := fun x => clip (t.delta e b) ⊥ (x*e.D))
      (B := fun x => e.D * (a.price w.hue b - a.price w.hue (b-x)))
      (R := fun x => e.D * a.rent w.hue (b-x)) (by simp [clip_zero]) ?_ ?_ ?_ ?_ r hr
    · intro x
      simpa using ((((price_deriv cnt w.hue (b-x)).comp x
        ((hasDerivAt_id' x).const_sub b)).const_sub (a.price w.hue b)).const_mul e.D)
    · exact continuous_const.mul (cnt.comp
        (continuous_const.prodMk (continuous_const.sub continuous_id)))

    · intro x y le
      exact clip_mono _ _ (mul_le_mul_of_nonneg_right le e.dp.le)
    · intro x hx y lt
      have px : 0 ≤ x*e.D := mul_nonneg hx.1 e.dp.le
      have py : 0 ≤ (y-x)*e.D := mul_nonneg (sub_nonneg.mpr lt.le) e.dp.le
      calc
        _ = clip (lower (x*e.D) (t.delta e b)) ⊥ ((y-x)*e.D) := by
          simp only [clip_rank, ← Lowers.lower_add py px, ← add_mul, sub_add_cancel]
          ring
        _ ≤ clip (t.delta e (b-x)) ⊥ ((y-x)*e.D) :=
          clip_mono_left (rebate ⟨hx.1,hx.2.le⟩) _ _
        _ ≤ (y-x)*e.D * a.rent w.hue (b-x) :=
          (h.shrink (sub_le_self _ hx.1)).clipnorm (sub_pos.mpr hx.2) dp cnt e py
        _ = _ := by ring
  rcases (rebate hr).eq_or_lt with eq|lt
  · exact eq
  · have bad := Ranked.rk_strictMono lt
    rw [h.price e he _ ⟨sub_nonneg.mpr hr.2,by linarith [hr.1]⟩] at bad
    rw [clip_rank,h.price e he b ⟨hb,by linarith⟩] at upper
    exfalso
    linarith

end


open Set

theorem Mine.isContour [w.U.CI] {e : ℕ+ → Bill a} (h : Mine t a s (range e) b L)
    (hb : 0 < b) (dp : deep (range e)) (cnt : Fluid a) :
    IsContour (fun n => (e n).D) (a.rent w.hue) b (fun n y => t.delta (e n) y) where
  pos n := (e n).dp
  cont := cnt.comp (continuous_const.prodMk continuous_id)
  mono le _ hy := h.toSounding.mono le hy.1 le_rfl
  price n y hy := h.price (e n) (mem_range_self n) y ⟨hy.1,by linarith [hy.2]⟩
  clipnorm n _ hy _ pd := (h.shrink hy.2).clipnorm hy.1 dp cnt _ pd
  lowering n _ hy _ hr := (h.shrink hy.2).lowering dp cnt (mem_range_self n) hr

variable {D : Daylight S} {H : Legend.Patch l}

theorem Sounding.formed [w.U.CI] (hs : Sounding t a s L) (e : Bill a)
    {x : ℝ} (hx : 0 ≤ x) :
    Formed w e.P j t.valid t.v (x • e.e) := by
  unfold Formed
  rw [← Trip.delta_eq]
  have eq : (fun y : w.Sky => limUnder y.f (fun z => (x • e.e) (e.P.loc j z.2)))
      = fun y => x * t.face e y :=
    funext fun y => ((t.tc e y).const_mul x).limUnder_eq
  rw [eq]
  exact hs.forms e hx

private theorem tangent_both (day : Ski o D H) {P : Province l} {u : Gallery P}
    {K f q} {b : ℚ}
    (snd : a.Sound D H) (showcase : a.Shows H u) (test : Tested a K f j q b w)
    (h : w.cap.Valid w.U) (v : Viewport w.U) (width : ∀ i, v.width i = 1) :
    IsContour (fun n => (a.site u n).D) (fun x => w.wage a x w.t) b
      (fun n y => KH.displacement P j h v (y • (a.site u n).e)) ∧
    ∀ n (x : ℝ), 0 ≤ x → Formed w P j h v (x • (a.site u n).e) := by
  have := test.ci
  let t : Trip w g j := ⟨h,v,funext width,test.slots,test.host.pins⟩
  obtain ⟨_, -, s, cut⟩ := snd.hasMint
  let e := showcase.bill test.host.belt
  let L := Gale.level w.votes + 1
  suffices mine : Mine t a s (range e) b L by
    have p := mine.isContour test.pos' (showcase.deep _) (showcase.fluid test.host.belt)
    simp only [Trip.delta_eq] at p
    exact ⟨p, fun n _ hx => mine.toSounding.formed (e n) hx⟩
  -- Repeat private ski setup.
  have good (m) := test.host.morning snd cut test.qpos
    (by linarith [test.cap, snd.pos K]) m

  exact {
    ord := snd.ordinary
    prismatic := day.prism w test.legal
    gale := day.gales w test.legal
    level := lt_add_one _
    cut := cut
    moor m := Trip.moor (s.earns cut _) (good m)
    crated m _ _ hd _ := by
      obtain ⟨-,-,ord,native,_,_,_,light,-⟩ := good m
      exact (day.bright.roof test.legal ord test.slots native light t.large).has hd _
    steady := test.steady
    price := showcase.exact_price _ test day.patrician t
  }

theorem Ski.tangent (day : Ski o D H) : TangentKit o D H where
  profile snd sh test h v wd := (tangent_both day snd sh test h v wd).1
  forms snd sh test h v wd := (tangent_both day snd sh test h v wd).2

end OAI.NumberTheory.Langlands.LatticeModifications.Filigree
