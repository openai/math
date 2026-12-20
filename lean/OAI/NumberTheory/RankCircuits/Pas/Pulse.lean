/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.PORSeam
public import OAI.NumberTheory.RankCircuits.Pas.Rod.Angle
public import OAI.NumberTheory.RankCircuits.Pas.Rod.Roller

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous HX Pas
set_option synthInstance.maxSize 4096


namespace Assembly.Cab
variable [PlaceAPI] {z : Archive} {p : HPrime}
variable {X : z.main.H.Obj} (F : Cab z) (K : Deck z p X)

lemma Rooted.steam {F K} {Y : X.Flag} (h : F.Rooted (p:=p) K Y) :
    ∃ B : Boiler F K, Mist 2 Y B.steam := by
  obtain ⟨s,d,e,f,hf,b,_,q,good,logp,link,limit,fare,size,depth,ns,bound,h⟩ := h
  exact ⟨⟨s,d,good,e,limit,depth,logp,fare,size,f,hf,link,q,ns,b,bound⟩,h⟩


variable (w : ℤ → ℝˢ)

private lemma strike_glide (n i x) :
    F.strike K w n i x =
      K.helm.glide ((K.retag (std (-n))).gun F.torch) (F.axle i) (iconst _ (x*w n)) := by
  rw [strike, Deck.swing,K.retag_helm]

private lemma strike_hum (n i x) :
    F.strike K w n i x = F.hum K .rollers (-n) i (ticks (x * w n)) := by
  rw [strike_glide,Board.glide, show tickMany (iconst z.Spect (x*w n)) =
    iconst _ (ticks (x*w n)) by
      refine arr_ext fun i => ?_
      rw [tickMany_apply,iconst_apply,iconst_apply]]
  rfl


variable {F K w}
private abbrev Both (w : ℤ → ℝˢ) :=
  ∀ n, 0 < w n ∧ w n ≼ₐ[Q 1000] 1 ∧ 1 ≼ₐ[Q 1000] w n

private abbrev beatStep (w : ℤ → ℝˢ) (j) := tick / w (-j)

omit [PlaceAPI] in
private lemma beatSt (hw : Both w) (n) {x : ℝˢ} {u} (hx : HasSt x u) :
    HasSt (ticks (x*w n) * beatStep w (-n)) u := by
  rw [beatStep,neg_neg,← mul_div_assoc]
  have h := ticks_phase (x*w n)
  have e : ticks (x*w n)*tick / w n - x =
      (ticks (x*w n)*tick - x*w n) / w n := by
    field_simp [(hw n).1.ne']
  trop only [h,e,hw n,hx]


private lemma hum_strike (hw : Both w) (j i b) :
    F.hum K .rollers j i b = F.strike K w (-j) i (b * beatStep w j) := by
  rw [strike_hum,neg_neg,beatStep,mul_assoc,div_mul_cancel₀ _ (hw _).1.ne',
    ticks,mul_div_cancel_right₀ _ tick_pos.ne',
    show hfloor (b:ℝˢ) = b by standardize; simp]

variable {C θ : ℝ} {Y : X.Flag} {B : Boiler F K}

private lemma beat_pitch
    (hw : Both w) (step : ∀ n, w (n+1) = hsqrt p.num * w n)
    (hp : p.num ≼ₐ[pasFuel] 1) (phase : HasSt ((traceP z.E p:ℝˢ)/hsqrt p.num) (2 * Real.cos θ))
    (hy : Mist 2 Y B.steam) (hc : 0 ≤ C) (h : F.Pulses K w Y C) :
    B.Pitch .rollers (beatStep w) θ C where
  cap := hp
  phase := phase
  rate := hc
  pos j := div_pos tick_pos (hw _).1
  rise j := by
    have e := step (-(j+1))
    rw [show -(j+1)+1 = -j by omega] at e
    rw [beatStep,beatStep,e]
    field_simp [show (hsqrt p.num) ≠ 0 by trop]
  range j := by unfold beatStep; rw [Gear.radius]; trop only [hw (-j)]
  node j := by unfold beatStep; trop only [hw (-j)]
  speed j _ b hb := by
    rw [hum_strike hw]
    generalize hb' : (b:ℝˢ) * beatStep w j = x at hb ⊢
    have k := h (-j) x hb
    let t := F.strike K w (-j) 2 x
    have e : (t • B.steam).nd B.steam ≤ₐ[2] z.main.G.ofReal C * |z.main.G.res x| :=
      ((hy.smul t).nd hy).symm.le.trans k
    change ((t • B.steam).nd B.steam).val ≤ₐ[2] _
    have d : (z.main.G.ofReal C * |z.main.G.res x|).val =ₐ[2] std C * |x| := by
      rw [← Scale.res_abs (by trop only [hb]),← Scale.res_std,
        ← Scale.res_mul (by trop only) (by trop only [hb])]
      rtrop only [hb]
    rtrop only [e,d]


private lemma strike_ready (F : Cab z) (hw : Both w) (n i) {x : ℝˢ} (hx : x ≼ 1) :
    Ready (F.axle i) (tickMany (iconst _ (x*w n))) :=
  .tick vol_volLong (.const ..) (fun _ => by rw [iconst_apply]; trop only [hx,hw n])

private lemma beat_steam (hw : Both w) (h : B.Pitch .rollers (beatStep w) θ C) :
    F.Beats K w B.steam C θ where
  wobble n m _ _ hi hj _ _ _ hx hy := by
    rw [strike_hum,strike_hum]
    exact h.wobble rfl hi hj (beatSt hw n hx) (beatSt hw m hy)
  formula n _ hi _ _ _ _ hx ha hb := by
    rw [strike_hum,strike_hum,strike_hum]
    exact h.formula rfl hi (beatSt hw n hx) (beatSt hw 0 ha) (beatSt hw (-1) hb)
  add n i x y hx hy := by
    rw [strike_glide,strike_glide,strike_glide,← mul_smul]
    have k : x+y ≼ 1 := by trop only [hx,hy]
    refine ((B.skid_tag _).glide_approx_add
      (F.strike_ready hw n i hx) (F.strike_ready hw n i hy) (F.strike_ready hw n i k)
      (by trop) ?_).mono (w:=2) (by trop)
    intro
    rw [iconst_apply,iconst_apply,iconst_apply, add_mul,sub_self]; trop only
  comm n m i j h x y hx hy := by
    rw [strike_glide,strike_glide]
    by_cases e : i=j
    · subst j
      obtain rfl := h.resolve_right (not_not.mpr rfl)
      exact (K.retag_tuned ..).move_comm_self (F.strike_ready hw n i hx) (F.strike_ready hw n i hy)
    exact (K.retag_tuned ..).move_comm (K.retag_tuned ..) (tag_amity K (-n) (-m))
      (F.strike_ready hw n i hx) (F.strike_ready hw m j hy)
      (F.axle_orth e) (.tick (.const ..)) (.tick (.const ..))

lemma Beats.congr {Y' : X.Flag} (h : F.Beats K w Y C θ) (k : Mist 2 Y' Y) :
    F.Beats K w Y' C θ where
  wobble n m _ _ hi hj _ _ _ hx hy :=
    ((k.smul _).nd (k.smul _)).le.trans (h.wobble n m hi hj hx hy)
  formula n _ hi _ _ _ _ hx ha hb :=
    (k.smul _).trans (Mist.trans (h.formula n hi hx ha hb) ((k.symm.smul _).smul _))
  add n i _ _ hx hy :=
    ((k.smul _).smul _).trans (Mist.trans (h.add n i hx hy) (k.symm.smul _))
  comm := h.comm


/-- Hot recurrence seam. -/
theorem pulse (F : Cab z) : F.Pulse := by
  intro p X K w hw step Y rooted C hc h
  obtain ⟨B,hy⟩ := rooted.steam
  have e : HPrime.num (std p) = std (p.val:ℝ) := by standardize; rfl
  exact (beat_steam hw (beat_pitch hw (e.symm ▸ step)
    (by rw [e]; trop) (phase_const K.test) hy hc h)).congr hy

end Assembly.Cab
end OAI.NumberTheory.RankCircuits
