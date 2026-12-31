module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.DiagMeetTransfer
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Needle
import OAI.NumberTheory.Langlands.FundamentalCurve.Contact.OverlapLaw.ErodeSet
import OAI.NumberTheory.Langlands.Profile.Translate
import OAI.NumberTheory.Langlands.Horizon

/-!
# Two erosions on the diagonal
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections Arith _root_.MeasureTheory _root_.Filter TimeGroup
open scoped Ac

namespace Level.IsTape

theorem scale_step {B : Base} {T : Tower B} (q : LieQuotient T.K)
    (p) (e : B.P.Eval p) (z : T.Z) :
    deltaPrime p * scale z =
      logPrime p * scale (TimeGroup.map q.proj z * ((T.motion q).alpha p e)⁻¹) := by
  rw [scale_mul,scale_map,scale_inv,
    show scale ((T.motion q).alpha p e) = _ from exp_logPrime p,deltaPrime]
  ring


variable {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K]
    {J : Type} [Finite J] {y i : J} {X : B.R.N}
    [TowerCompletionAPI] [LevelSourceAPI]
    {q : LieQuotient T.K} {r : ℝ} {t : Tape B.P r} {l : t.Label q.G}
    (hl : (Level.lie q).IsTape l) {w : ℝ} (hw : 0 ≤ w)
    [HaveUnaryGerm] [HaveContact] [T.ProductLaws]
    (hn : Needle T) (hi : i ≠ y)

include hn hi

theorem erode_pass (z : T.Z) {s : ℝ} (hs : 0 ≤ s) {x a : Profile q.G}
    (hx : x.mass ≤ w) (ha : a.mass ≤ w)
    (h : 0 < s → ∀ b, 0 < a b →
      s ≤ scale b * (x (b * TimeGroup.map q.proj z) - a b)) :
    T.diagMeet y i z s (hl.notch hw x) (hl.notch hw a) = s * (t.mult * a.mass) := by
  refine hl.transfer hw hi z s x a _ ?_
  filter_upwards [hn q] with p hp e
  dsimp only
  rw [Place.Eval.tapeOverlap, Place.Eval.overlap_comm, ← Place.Eval.tapeOverlap,
    ← mul_assoc _ s, scale_step q p e, mul_assoc (logPrime p)]
  let k := TimeGroup.map q.proj z * ((T.motion q).alpha p e)⁻¹
  rw [← a.mass_right k]
  refine (hl.overlapLaw_prime p e).erode_set ((a.mass_right k).le.trans ha) hx
    isCompact_singleton (logPrime_pos p).le (hp e).1.ge
    (mul_nonneg (scale_pos k).le hs) ?_
  rintro h' b _ hb rfl
  change TimeGroup q.G at b
  rw [Profile.right_apply] at hb ⊢
  have hs' := pos_of_mul_pos_right h' (scale_pos k).le
  have he := mul_le_mul_of_nonneg_left (h hs' _ hb) (scale_pos k).le
  rw [← mul_assoc,scale_mul b k⁻¹,scale_inv,mul_comm (scale b),
    mul_inv_cancel_left₀ (scale_ne_zero k),
    show b * k⁻¹ * TimeGroup.map q.proj z = b * (T.motion q).alpha p e by
      simp [k,mul_assoc]] at he
  rw [← le_sub_iff_add_le',div_le_iff₀' (scale_pos _)]
  exact he


theorem erode_here {s : ℝ} (hs : 0 ≤ s) {x a : Profile q.G}
    (hx : x.mass ≤ w) (ha : a.mass ≤ w)
    (h : 0 < s → ∀ b, 0 < x b → s ≤ scale b * (a b - x b)) :
    T.diagMeet y i 1 s (hl.notch hw x) (hl.notch hw a) = s * (t.mult * x.mass) := by
  refine hl.transfer hw hi 1 s x a _ ?_
  filter_upwards [hn q] with p hp e
  dsimp only
  rw [map_one,one_mul,scale_one,mul_one, ← mul_assoc _ s]
  refine (hl.overlapLaw_prime p e).erode_set hx ((a.mass_right _).le.trans ha)
    isCompact_singleton (deltaPrime_pos p).le (hp e).2.ge hs ?_
  rintro hs' b _ hb rfl
  rw [Profile.right_apply,inv_inv,inv_mul_cancel_right,← le_sub_iff_add_le',
    div_le_iff₀' (scale_pos _)]
  exact h hs' b hb

end Level.IsTape
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
