module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Picture
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Circle
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.House

/-!
# Compatibility of the low and high profiles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower
open Shadow Standard
open scoped Ac

variable {B : Base} [B.R.NeutralTensor]
variable (T : Tower B) [SecondCountableTopology T.K]
  [∀ L : T.Level, L.CompactLaws] [∀ L : T.Level, L.CoreScores]
  [T.ApertureRules] [T.Sized] [T.Fabric] [T.high.Table]

theorem amplified [T.WireTransition] : T.canvas.Amplifies where
  rat := T.strengthen (L := T.low) (M := T.high) bot_le
  height {x} h := by
    obtain ⟨w,f,rfl⟩ := T.low.frame_good.toSound.cover x
    have r := (T.low.frame_good.pres w).rat_iff.mp h
    exact ((T.high.frame_good.pres w).height
      (WireTransition.wireRat_mono bot_le r)).trans
        ((T.low.frame_good.pres w).height r).symm

omit [T.Sized] [T.Fabric] [T.high.Table] in
theorem allowed (L : T.Level) {S x} (h : L.score.rat x) :
    Standard.Allowed L.score L.circles S True x ↔
      (∀ p ∈ S, ∀ e : Evaluations B p, (T.ambientAperture e).pole 0 x) ∧
      ∀ p : Nat.Primes, ∃ a, ∀ e : Evaluations B p, (T.ambientAperture e).pole a x := by
  simp_rw [L.center_pole _ h,EReal.coe_zero,neg_zero]
  constructor
  · intro s
    refine ⟨fun p hp e => s.retained hp (L.center_over e),fun p => ?_⟩
    obtain ⟨a,g⟩ := s.bounded trivial p
    exact ⟨-a,fun e => by rw [EReal.coe_neg,neg_neg]; exact g _ (L.center_over e)⟩
  · rintro ⟨g,f⟩
    refine ⟨h,fun hp k => ?_,fun _ p => ?_⟩
    · obtain ⟨e,rfl⟩ := L.over_iff.mp k
      exact g _ hp e
    · obtain ⟨a,s⟩ := f p
      refine ⟨-a,fun _ k => ?_⟩
      obtain ⟨e,rfl⟩ := L.over_iff.mp k
      rw [EReal.coe_neg]
      exact s e

variable [T.WireTransition]

theorem hard_iff {S : Cof} {x} (h : T.low.score.rat x) :
    T.right.OK S.val x ↔ T.canvas.Hard S x :=
  (T.allowed _ h).trans (T.allowed T.high (T.amplified.rat h)).symm

omit [T.WireTransition] in
theorem canvas_wide : Nonempty T.canvas.Wide := ⟨{
  rank := T.right.scope.rank
  window := T.ambientAperture
  law := ApertureRules.ambient
  enlarge := ⟨fun _ _ _ hx => hx.1, fun _ => rfl⟩
  closed := (Fabric.good (T := T)).closed
  ruler x := by
    obtain ⟨w,f,rfl⟩ := T.low.frame_good.toSound.cover x
    exact ((T.low.frame_good.pres w).rank f).trans ((T.high.frame_good.pres w).rank f).symm
  bounded {S x} h p := by
    change Standard.Allowed T.high.score T.high.circles S.val True x at h
    obtain ⟨c,b⟩ := h.bounded trivial p
    refine ⟨|c|,abs_nonneg _,fun t e => ?_⟩
    change (T.ambientAperture e).pole _ (T.high.score.tr (time _ t) x)
    rw [T.high.center_pole e (T.high.score.rat_tr _ h.rat),
      T.high.score.depth_tr _ _ h.rat,mul_comm |c|,
      ← EReal.coe_neg, ← mul_neg,EReal.coe_mul]
    exact mul_le_mul_of_nonneg_left
      ((EReal.coe_le_coe (neg_abs_le _)).trans
        (b _ (T.high.circles.action (T.high.center_over e) (time _ t))))
      (by exact_mod_cast (Real.exp_pos t).le)
  strict {S x} h p hp e t :=
    ((T.allowed T.high (h.tr _).rat).mp (h.tr (time _ t))).1 _ hp e
}⟩

theorem solid : T.canvas.Solid where
  toGood := Fabric.good (T := T)
  hard h := (T.hard_iff h.rat).mp h
  wide := T.canvas_wide

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
