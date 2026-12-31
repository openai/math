module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Slide

/-!
# Pinching depth for a satellite
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC

open Shape

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
variable {f : Fan S} {e : Season f F}
variable {T : Trait S} {N : Precision S}

lemma ball_dvd {x y : unitBall F.K} (h : ‖y‖ ≤ ‖x‖) : x ∣ y := by
  by_cases hx : x = 0
  · rw [hx,norm_zero,norm_le_zero_iff] at h
    simp [h]
  have hz := norm_pos_iff.mpr hx
  refine ⟨⟨(y : F.K) / x, ?_⟩,Subtype.ext ?_⟩
  · rw [mem_unitBall,norm_div]; exact (div_le_one hz).mpr h
  · exact (mul_div_cancel₀ _ (norm_pos_iff.mp (show 0 < ‖(x:F.K)‖ from hz))).symm

lemma ball_root (x : unitBall F.K) {n : ℕ} (hn : 0 < n) :
    ∃ y : unitBall F.K, y^n = x := by
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (x : F.K) hn
  exact ⟨⟨y,by rw [mem_unitBall, ← pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_one hn.ne',
    ← norm_pow, one_pow, hy]; exact x.2⟩, Subtype.ext hy⟩

def stretch (_e : Season f F) (a : unitBall F.K) := (f.W : ℝ) * -Real.log ‖a‖

lemma stretch_nonneg (a : unitBall F.K) : 0 ≤ stretch e a :=
  mul_nonneg f.W_pos.le (neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) a.2))

lemma stretch_mul {a b : unitBall F.K} (h : a * b ≠ 0) :
    stretch e (a*b) = stretch e a + stretch e b := by
  rw [stretch, norm_mul, Real.log_mul]
  · simp only [stretch]; ring
  all_goals rw [norm_ne_zero_iff]; rcases mul_ne_zero_iff.mp h with ⟨_,_⟩; assumption

lemma rung_exp {a : unitBall F.K} (ha : a ≠ 0) (r) :
    Real.exp (-(f.depths (stretch e a)).rung r) = ‖a ^ weight f r‖ := by
  rw [rung_time, stretch, mul_div_cancel_left₀ _ f.W_pos.ne', mul_neg, neg_neg, Real.exp_nat_mul,
    Real.exp_log (norm_pos_iff.mpr ha), norm_pow]

/-- Scaled dial vector with boundary u. -/
structure Pin (e : Season f F) (y : S.Rung → unitBall F.K) where
  a : unitBall F.K
  u : unitBall F.K
  v : S.Rung → unitBall F.K
  dial : a * u = f.sprout e.t
  coord r : a ^ weight f r * v r = y r
  pivot : ‖u‖ = 1 ∨ ∃ r, ‖v r‖ = 1

variable (h : e.Active T N)
include h

lemma sprout_ne : f.sprout e.t ≠ 0 := by rw [← norm_ne_zero_iff, h.sprout]; exact Real.exp_ne_zero _

lemma stretch_sprout : stretch e (f.sprout e.t) = e.radius := by
  rw [stretch,h.sprout,Real.log_exp,neg_neg]
  rw [Season.radius,Fan.radius,mul_assoc]

lemma exists_pin (y : S.Rung → unitBall F.K) : Nonempty (Pin e y) := by
  classical
  choose z hz using fun r => ball_root (y r) (weight_pos (f:=f) r)
  let c : Option S.Rung → unitBall F.K := fun
    | none => f.sprout e.t
    | some r => z r
  obtain ⟨i,hi⟩ := Finite.exists_max (fun i => ‖c i‖)
  choose w hw using fun j => ball_dvd (hi j)
  have pne := norm_pos_iff.mpr (sprout_ne h)
  have he : w i = 1 := mul_left_cancel₀ (norm_pos_iff.mp (pne.trans_le (hi none))) (by rw [mul_one,← hw])
  refine ⟨⟨c i,w none,fun r => w (some r) ^ weight f r,(hw none).symm,
    fun r => by rw [← mul_pow, ← hw]; exact hz r,?_⟩⟩
  cases i with
  | none => left; rw [he,norm_one]
  | some r => right; exact ⟨r,by rw [he,one_pow,norm_one]⟩

namespace Pin
variable {y : S.Rung → unitBall F.K} (g : Pin e y)

lemma ne : g.a * g.u ≠ 0 := by rw [g.dial]; exact sprout_ne h

lemma a_ne : g.a ≠ 0 := (mul_ne_zero_iff.mp (ne h g)).1
lemma u_ne : g.u ≠ 0 := (mul_ne_zero_iff.mp (ne h g)).2

lemma stretches : stretch e g.a + stretch e g.u = e.radius := by
  rw [← stretch_mul (ne h g), g.dial, stretch_sprout h]

lemma a_le : stretch e g.a ≤ e.radius := by
  rw [← stretches h g]
  exact le_add_of_nonneg_right (stretch_nonneg _)

lemma u_le : stretch e g.u ≤ e.radius := by
  rw [← stretches h g]
  exact le_add_of_nonneg_left (stretch_nonneg _)

lemma button : (f.depths (stretch e g.a)).Button y := by
  intro r
  rw [rung_exp (a_ne h g), ← g.coord r, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (g.v r).2

lemma button_iff {s} (hs : s ≤ e.radius) :
    (f.depths s).Button y ↔ s ≤ stretch e g.a := by
  refine ⟨fun b => ?_, fun hg => (button h g).mono (f.depths_mono hg)⟩
  rcases g.pivot with hu | ⟨r,hr⟩
  · rwa [← stretches h g, show stretch e g.u = 0 by simp [stretch,hu], add_zero] at hs
  have := b r
  rw [← g.coord, norm_mul, hr, mul_one, ← rung_exp (a_ne h g), Real.exp_le_exp,
    neg_le_neg_iff, rung_time, rung_time, mul_le_mul_iff_right₀ (Nat.cast_pos.mpr (weight_pos _)),
    div_le_div_iff_of_pos_right f.W_pos] at this
  exact this

variable (x : e.C.Framed) (q : Cable S F) (g : Pin e (zeroeth q))

lemma link : f.Link e.C (e.start + stretch e g.a) x.strings (sat e x q).strings :=
  (sat_link h x q (stretch_nonneg _) (a_le h g)).mpr (button h g)

lemma loss : e.loss x.strings (sat e x q).strings = stretch e g.u := by
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨stretch_nonneg _,u_le h g, ?_⟩
    rw [Season.finish, ← stretches h g, ← add_assoc, add_sub_cancel_right]
    exact link h x q g

  rintro s ⟨hs,hs',hb⟩
  have hr := sub_le_self e.radius hs
  rw [Season.finish, add_sub_assoc,sat_link h x q (sub_nonneg.mpr hs') hr, button_iff h g hr] at hb
  linarith [stretches h g]

end Pin

def pinch (f : Fan S) (a : unitBall F.K) (q : Cable S F) : Cable S F :=
  fun r => WittVector.teichmuller R.p (a ^ weight f r) * q r

omit h in
lemma zeroeth_pinch (a : unitBall F.K) (q : Cable S F) (r) :
    zeroeth (pinch f a q) r = a ^ weight f r * zeroeth q r := by
  rw [zeroeth,pinch,map_mul]
  simp [zeroeth, -map_pow]

lemma exists_sat_pinch (hc : BoxReady e.C)
    {a : unitBall F.K} (ha : a ≠ 0) (x : e.C.Framed) {y : e.C.Strings}
    (hy : f.Link e.C (e.start + stretch e a) x.strings y) :
    ∃ q, (sat e x (pinch f a q)).strings = y := by
  have hd := f.depths_native (add_pos_of_pos_of_nonneg h.start_pos (stretch_nonneg (e:=e) a))
  have hw (r) : ‖tick e r * a ^ weight f r‖ =
      Real.exp (-(f.depths (e.start + stretch e a)).rung r) := by
    rw [norm_mul,norm_tick h, ← rung_exp (e:=e) ha, gate, ← Real.exp_add,
      rung_time,rung_time,rung_time]
    congr 1; ring
  obtain ⟨q,m⟩ := exists_ply_unit hc hd x hy hw
  refine ⟨q,?_⟩
  rw [sat]
  convert m using 3
  funext r
  rw [scale,pinch,← mul_assoc, ← map_mul]
  rfl

omit h in
lemma norm_eq_of_stretch {a b : unitBall F.K} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : stretch e a = stretch e b) : ‖a‖ = ‖b‖ := by
  rw [stretch,stretch,mul_right_inj' f.W_pos.ne', neg_inj] at h
  simpa only [Real.exp_log (norm_pos_iff.mpr ha),Real.exp_log (norm_pos_iff.mpr hb)]
    using congrArg Real.exp h

/-- Normalized representation uses through the *actual* truncated duration,
not just the entrance, to scale all Witt coordinates. -/
lemma normalized (hc : BoxReady e.C)
    (x : e.C.Framed) {y : e.C.Strings} (hy : e.Fits x.strings y) :
    ∃ (a u : unitBall F.K) (q : Cable S F), a * u = f.sprout e.t ∧
      (‖u‖ = 1 ∨ ∃ r, ‖zeroeth q r‖ = 1) ∧
      (sat e x (pinch f a q)).strings = y := by
  obtain ⟨z,rfl⟩ := exists_sat h hc x hy
  obtain ⟨g⟩ := exists_pin h (zeroeth z)
  obtain ⟨q,m⟩ := exists_sat_pinch h hc (g.a_ne h) x (g.link h x z)
  refine ⟨g.a,g.u,q,g.dial,?_,m⟩
  obtain ⟨p⟩ := exists_pin h (zeroeth (pinch f g.a q))
  have tu : stretch e g.u = stretch e p.u := by
    rw [← g.loss h x z, ← p.loss h x _, m]
  have ta : ‖g.a‖ = ‖p.a‖ := by
    apply norm_eq_of_stretch (e:=e) (g.a_ne h) (p.a_ne h)
    linarith [g.stretches h,p.stretches h]
  rcases p.pivot with huv | ⟨r,hr⟩
  · left; exact (norm_eq_of_stretch (g.u_ne h) (p.u_ne h) tu).trans huv
  right
  refine ⟨r, ?_⟩
  have := congrArg norm (p.coord r)
  rw [zeroeth_pinch, norm_mul,norm_mul,norm_pow,norm_pow, ta, hr,
    mul_right_inj' (pow_ne_zero _ (norm_ne_zero_iff.mpr (p.a_ne h)))] at this
  exact this.symm

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC
