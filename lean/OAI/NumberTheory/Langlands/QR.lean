module

public import OAI.NumberTheory.Langlands.PricePeriod
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Leg

import OAI.NumberTheory.Langlands.ResonanceBridge
import OAI.NumberTheory.Langlands.Resonant
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.Score.Layer
import OAI.NumberTheory.Langlands.PrismScore
import OAI.NumberTheory.Langlands.Win.Room.WinRoomBasic

/-!
# Distant pitch: comparison via another radix

Broad equality maps into both narrower ramps, leaving a deficit
controlled by loss on the earlier bin.
-/

public section

namespace OAI.NumberTheory.Langlands.AR

variable {I : Type} {n : I → ℝ} {R : AR n} {S : R.Stationary} {v : I}
  {X Y : R.C}
  {a b : Score (Sb (R.gen X))} {c d : Score (Sb (R.gen Y))}
  {H : ℝ}

private lemma post_le_sp (U : Sb (R.gen X)) (ha : ∀ t ∈ Set.Ioc 0 H, a.ge t ≤ U) :
    R.post v X H a ≤ R.sp v U 0 H := by
  refine iSup₂_le fun t ht => Mor.push_le_iff.mpr ?_
  rw [(R.sp_strict v U).pull ht.1.le ht.2]
  exact R.sp_mono v (ha t ht) 0 t

private lemma push_post (f : Mor X Y)
    (h : ∀ t ∈ Set.Ioc 0 H, (R.gen.map f).push (a.ge t) ≤ c.ge t) :
    (((R.win v).map f).seg 0 H).push (R.post v X H a) ≤ R.post v Y H c := by
  rw [Mor.push_le_iff, post]
  refine iSup₂_le fun t ht => ?_
  rw [← Mor.push_le_iff, ← Mor.seq_push, Mor.seg_nat _ le_rfl ht.2, Mor.seq_push]
  exact le_iSup₂_of_le t ht (Mor.push_mono _ (R.sp_natural v f (h t ht) 0 t))

private lemma rk_post (P : R.Room S v X) (hH : 0 ≤ H) (ha : a.InRange 0 H) :
    rk (R.post v X H a) = ∫ t in Set.Ioc 0 H, rk (a.ge t) := by
  have := (P.prism.sends_bounded ha.bounded).rk_sub
  rwa [P.prism_send hH ha, P.rk_lift, mul_zero, zero_add, P.rk_zero, sub_zero,
    Score.layer ha] at this

lemma gap_narrow (P : R.Room S v X) (Q : R.Room S v Y)
    (f : Mor X Y) (U : Sb (R.gen X))
    (hH : 0 ≤ H)
    (ha : a.InRange 0 H) (hb : b.InRange 0 H) (hc : c.InRange 0 H) (hd : d.InRange 0 H)
    (he : P.prism.send a = P.prism.send b)
    (hr : ∀ t ∈ Set.Ioc 0 H, rk (a.ge t) = rk (c.ge t))
    (hu : ∀ t ∈ Set.Ioc 0 H, a.ge t ≤ U)
    (h₁ : ∀ t ∈ Set.Ioc 0 H, (R.gen.map f).push (a.ge t) ≤ c.ge t)
    (h₂ : ∀ t ∈ Set.Ioc 0 H, (R.gen.map f).push (b.ge t) ≤ d.ge t) :
    gap (Q.prism.send c) (Q.prism.send d) ≤
      rk (R.sp v U 0 H ⊓ (((R.win v).map f).seg 0 H).ker) := by
  let F := ((R.win v).map f).seg 0 H
  rw [P.prism_send hH ha, P.prism_send hH hb] at he
  rw [Q.prism_send hH hc, Q.prism_send hH hd, Q.gap_lift]
  let x := R.post v X H a
  have hx : rk x = rk (R.post v Y H c) := by
    rw [rk_post P hH ha, rk_post Q hH hc]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hr
  have hj : rk (F.push x) + rk (x ⊓ F.ker) = rk x := (len _).sb_push_add F x
  have hi : F.push x ≤ R.post v Y H c ⊓ R.post v Y H d :=
    le_inf (push_post f h₁) (by unfold x; rw [P.lift_inj he]; exact push_post f h₂)
  rw [gap, ← hx, ← hj]
  exact (sub_le_iff_le_add'.mpr (add_le_add (rk_mono hi)
    (rk_mono (inf_le_inf_right _ (post_le_sp U hu)))))

end OAI.NumberTheory.Langlands.AR

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

noncomputable section

open Price Mixed

namespace Bin

variable {F : GField} (b : Bin F)

@[expose] def stroke (u : ℝ) : Profile F.G := leg b.x b.ℓ b.g (b.h * u)

lemma stroke_step (u : ℝ) : (b.stroke u).Step := step_leg ..

lemma stroke_one : b.stroke 1 = b.profile := by
  rw [stroke, mul_one, leg, ℓ, add_sub_cancel, profile]

lemma stroke_le {u : ℝ} (hu : u ≤ 1) : b.stroke u ≤ b.profile :=
  (leg_mono _ _ _ (mul_le_mul_of_nonneg_left hu b.h_pos.le)).trans b.stroke_one.le

lemma smul_stroke (s : NNReal) : s • b.stroke 1 = b.stroke (s * 1) := by
  classical
  ext z
  simp [stroke, leg_apply, max_eq_left b.h_pos.le,
    max_eq_left (mul_nonneg b.h_pos.le s.coe_nonneg)]
  split
  · exact mul_comm ..
  · simp

lemma profile_mass : b.profile.mass = b.h * (b.ℓ / Nat.card F.G) := by
  rw [← b.stroke_one, stroke, mul_one, mass_leg _ _ b.ℓ_pos.le b.h_pos.le]

lemma profile_mass_pos : 0 < b.profile.mass := by
  rw [b.profile_mass]
  exact mul_pos b.h_pos (div_pos b.ℓ_pos (Nat.cast_pos.mpr Nat.card_pos))

lemma stroke_mass {u : ℝ} (hu : 0 ≤ u) : (b.stroke u).mass = u * b.profile.mass := by
  rw [stroke, b.profile_mass, mass_leg _ _ b.ℓ_pos.le (mul_nonneg b.h_pos.le hu)]
  ring

end Bin

namespace Machine

variable {o : OrdFrame} {T : PlaceTower}
  {F : GField} {n : ℕ} {M : Machine o T}
  (h : M.Medium) {m : o.Axes} (hm : 0 < m.ρ)
  {α : ℝ} (ha : 0 < α)

variable (M m α) in
@[expose] def pulse (W : o.Width) (b : Bin F) :=
  ((M.reed F m W).ramp b.profile).scale α

include h hm ha

lemma pulse_bar {W : o.Width} (hw : 0 < W.w) (b : Bin F) :
    (M.pulse m α W b).Bar 1 α (fun u => M.slot F m W (b.stroke u)) := by
  have hb := (h.toSlots.valid hm hw).bar_ramp zero_lt_one ha b.stroke (b.stroke_step _)
    (fun s _ => b.smul_stroke s)
  rwa [one_mul, b.stroke_one] at hb

section
variable {W : o.Width} (hw : 0 < W.w) (b : Bin F)
include hw

private lemma pulse_band : (M.pulse m α W b).InRange 0 α := by
  simpa only [one_mul] using (pulse_bar h hm ha hw b).band

private lemma pulse_ge (t) (ht : t ∈ Set.Ioc 0 α) :
    (M.pulse m α W b).ge t = M.slot F m W (b.stroke (1 - t/α)) :=
  (pulse_bar h hm ha hw b).ge t ht.1 (by simpa using ht.2)

private lemma pulse_small (t) (ht : t ∈ Set.Ioc 0 α) :
    (M.pulse m α W b).ge t ≤ M.slot F m W b.profile := by
  rw [pulse_ge h hm ha hw b t ht]
  exact h.toSlots.slot_mono (b.stroke_step _) b.step
    (b.stroke_le (sub_le_self _ (div_nonneg ht.1.le ha.le)))

private lemma pulse_push {U : o.Width} (hu : 0 < U.w) {i : Ix} (hop : Hop U.w W.w i)
    (t) (ht : t ∈ Set.Ioc 0 α) :
    (M.gen.map (rad F m U W i)).push ((M.pulse m α U b).ge t) ≤
      (M.pulse m α W b).ge t := by
  rw [pulse_ge h hm ha hw b t ht, pulse_ge h hm ha hu b t ht, h.rad_slot hop (b.stroke_step _)]

private lemma pulse_ge_rank (hb : b.profile.mass ≤ W.w)
    (t) (ht : t ∈ Set.Ioc 0 α) :
    rk ((M.pulse m α W b).ge t) = m.r F * ((1 - t/α) * b.profile.mass) := by
  rw [pulse_ge h hm ha hw b t ht, h.slot_rank (b.stroke_step _),
    b.stroke_mass (sub_nonneg.mpr ((div_le_one ha).mpr ht.2)), min_eq_right]
  exact (mul_le_of_le_one_left b.profile_mass_pos.le
    (sub_le_self _ (div_nonneg ht.1.le ha.le))).trans hb

end

variable {W : o.Width} {v : FinPlace (T.K n)} {b c : Bin F}
  (he : b.profile.mass = c.profile.mass)

omit hm ha in
include h he in
private lemma stroke_rank_eq (m : o.Axes) (W : o.Width) (u : ℝ) (hu : 0 ≤ u) (_ : u ≤ 1) :
    rk (M.slot F m W (b.stroke u)) = rk (M.slot F m W (c.stroke u)) := by
  rw [h.slot_rank (b.stroke_step _), h.slot_rank (c.stroke_step _),
    b.stroke_mass hu, c.stroke_mass hu, he]

include he

open Filter in
theorem pulse_gap [Win.RoomAPI] (hF : F ≤ T.K n)
    (Q : (M.ar n).Room (M.shift n) v (tape F m W)) (hb : b.profile.mass ≤ W.w)
    (hbroad : ∀ᶠ y in atTop, ∀ s t, 0 ≤ s → s < t → t ≤ 1 →
      M.sp n v (M.slot F m (o.width y) (b.stroke s)) 0 ((t-s)*α) ≤
      M.sp n v (M.slot F m (o.width y) (c.stroke t)) 0 ((t-s)*α)) :
    let x := Q.prism.send (M.pulse m α W b)
    let z := Q.prism.send (M.pulse m α W c)
    gap x z = gap z x ∧
      v.toPlace.weight * gap x z ≤ m.ρ * b.ω * b.fee (M.C F) W.w := by
  have hw := b.profile_mass_pos.trans_le hb
  constructor
  · have hr := Q.prism.bar_rank_eq ha (pulse_bar h hm ha hw b)
      (pulse_bar h hm ha hw c) (stroke_rank_eq h he m W)
    rw [gap, gap, hr, inf_comm]
  obtain ⟨q,hq⟩ := exists_ne v.p
  obtain ⟨y,hy,hyw,hyb⟩ := (hbroad.and ((eventually_ge_atTop W.w).and
    (eventually_ge_atTop (b.active q)))).exists
  let U := o.width y
  have e : U.w = y := OrdFrame.width_w (hw.le.trans hyw)
  have hle : W.w ≤ U.w := hyw.trans_eq e.symm
  have hu := hw.trans_le hle
  have hop : Hop U.w W.w (Finsupp.single q (U.w - W.w)) :=
    ⟨Finsupp.single_nonneg.mpr (sub_nonneg.mpr hle), hw.le, by simp⟩
  let P := (M.ar n).rooms (M.shift n) v (tape F m U)
  have same : P.prism.send (M.pulse m α U b) = P.prism.send (M.pulse m α U c) := by
    rw [P.prism.bar_eq_iff ha (pulse_bar h hm ha hu b) (pulse_bar h hm ha hu c)
      (stroke_rank_eq h he m U)]
    intro s t hs hst ht
    rw [P.prism_strip, P.prism_strip]
    exact P.lift_mono (hy s t hs hst ht)
  have hh := AR.gap_narrow P Q (rad F m U W _) _ ha.le
    (pulse_band h hm ha hu b) (pulse_band h hm ha hu c)
    (pulse_band h hm ha hw b) (pulse_band h hm ha hw c) same
    (fun t ht => (pulse_ge_rank h hm ha hu b (hb.trans hle) t ht).trans
      (pulse_ge_rank h hm ha hw b hb t ht).symm)
    (pulse_small h hm ha hu b)
    (pulse_push h hm ha hw b hu hop) (pulse_push h hm ha hw c hu hop)
  have hl := h.loss_le hF m q hop b hb (hyb.trans_eq e.symm) v hq.symm α
  rw [loss, ← M.win_kernel hop] at hl
  exact (mul_le_mul_of_nonneg_left hh v.toPlace.weight_pos.le).trans hl

end Machine
end
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
