module

public import OAI.NumberTheory.Langlands.WireSys.WireFlag
import OAI.NumberTheory.Langlands.WireSys.Estimates
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.IndepPair.ScoreTensorMoments
import Mathlib.Tactic.LinearCombination

/-!
# Repetition across fresh wires

Flags that replicate with only additive growth budget for the squared
norm have nonpositive pairing with any test on a fresh wire.
We maximize twice the cross pairing less the norm budget; this must be
nonpositive, else it would become unbounded by replication. Now scale
the test.
-/

public section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

variable {C : Ac} [Tensor C] (S : WireSys C) [S.Complete]
  {X Y Z : C}

/-- Quiet even against arbitrary flag tests. -/
@[expose] def Quiet (z : S.Silk Z) : Prop :=
  ∀ X (t : S.Silk X), S.cross t z ≤ 0

/-- Extend a flag and associated budget by another copy. -/
@[expose] def CanAppend (P : ∀ {X}, S.Silk X → ℝ → Prop)
    (x : S.Silk X) (a : ℝ) (y : S.Silk Y) (b : ℝ) : Prop :=
  ∃ Z, ∃ e : IsoA (X ⊗ₒ Y) Z,
    P (S.slide e (S.blend x y)) (S.mass Y * a + S.mass X * b)

theorem quiet_repeat (P : ∀ {X}, S.Silk X → ℝ → Prop)
    (cost : ∀ {X} (x : S.Silk X) (a), P x a → x.pair x ≤ a)
    (z : S.Silk Z) (b : ℝ) (hz : P z b) (hm : 0 < S.mass Z)
    (step : ∀ {X} (x : S.Silk X) (a), P x a →
      S.CanAppend P x a x a ∨ S.CanAppend P x a z b) :
    S.Quiet z := by
  intro Y t
  have nonpos (v : S.Silk Y) : 2 * S.cross v z ≤ S.mass Y * b := by
    let Earn {X} (x : S.Silk X) (a p : ℝ) :=
      p * S.mass X + S.mass Y * a ≤ 2 * S.cross v x
    let R (p : ℝ) : Prop :=
      ∃ X, 0 < S.mass X ∧ ∃ x : S.Silk X, ∃ a, P x a ∧ Earn x a p
    have ub {p} (hp : R p) : p ≤ v.pair v := by
      obtain ⟨X,mx,x,a,hx,h⟩ := hp
      have ineq := sq_nonneg ((S.fstF X v).d2 (S.sndF Y x))
      rw [Score.d2_sq (Score2.l2 _) (Score2.l2 _), pair_fstF, pair_sndF] at ineq
      have c := mul_le_mul_of_nonneg_left (cost x a hx) (S.mass_nonneg Y)
      unfold Earn cross at h
      apply le_of_mul_le_mul_right _ mx
      linear_combination ineq + c + h
    have plus {p q a b X Z} {x : S.Silk X} {y : S.Silk Z}
        (mx : 0 < S.mass X) (mz : 0 < S.mass Z) (hx : Earn x a p) (hy : Earn y b q)
        (hp : S.CanAppend P x a y b) : R (p + q) := by
      obtain ⟨_,e,h⟩ := hp
      have m := (S.mass_iso e).symm.trans (S.mass_tensor ..)
      refine ⟨_, m.symm ▸ mul_pos mx mz, _, _, h, ?_⟩
      dsimp only [Earn]
      rw [m, cross_slide]
      linear_combination
        (mul_le_mul_of_nonneg_left hx mz.le) + (mul_le_mul_of_nonneg_left hy mx.le) +
        2 * S.cross_blend v x y
    by_contra! gt
    let p := (2 * S.cross v z - S.mass Y * b) / S.mass Z
    have pos : 0 < p := div_pos (sub_pos.mpr gt) hm
    have h : Earn z b p :=
      add_le_of_le_sub_right ((le_div_iff₀ hm).mp le_rfl)
    have grows (n : ℕ) : ∃ q ≥ p, n * p ≤ q ∧ R q := by
      induction n with
      | zero => exact ⟨p, le_rfl, by simpa using pos.le, Z, hm, z, b, hz, h⟩
      | succ n ih =>
        obtain ⟨q,pq,lq,X,mx,x,a,px,hx⟩ := ih
        rw [Nat.cast_succ, add_mul, one_mul]
        rcases step x a px with d|d
        · exact ⟨_, pq.trans (le_add_of_nonneg_right (pos.le.trans pq)),
            add_le_add lq pq, plus mx mx hx hx d⟩
        · exact ⟨_, pq.trans (le_add_of_nonneg_right pos.le),
            add_le_add lq le_rfl, plus mx hm hx h d⟩
    obtain ⟨n,hn⟩ := exists_nat_gt (v.pair v / p)
    obtain ⟨q,-,lq,rq⟩ := grows n
    exact ((div_lt_iff₀ pos).mp hn).not_ge (lq.trans (ub rq))
  by_contra! pos
  obtain ⟨a,ga⟩ := exists_gt (max 0 (S.mass Y * b / (2 * S.cross t z)))
  obtain ⟨ha,g⟩ := max_lt_iff.mp ga
  have le := nonpos (t.scale a)
  rw [cross, fstF_scale, Score2.toScore_scale, Score.scale_pair _ _ ha.le,
    mul_left_comm] at le
  exact ((div_lt_iff₀ (mul_pos zero_lt_two pos)).mp g).not_ge le

theorem cross_independent [S.Independent] (x : S.Silk X) (y : S.Silk Y) :
    S.cross x y = x.mean * y.mean :=
  (S.pair X Y).pair_left_right x y

variable {S} {T : WireSys C} [T.Complete] [S.Independent]

/-- Flags from an independent system. -/
theorem Emb.quiet (e : S.Emb T) {x : S.Silk X} (hz : x.mean = 0) (hm : 0 < S.mass X) :
    T.Quiet (e.pushF x) := by
  let P {Y} (z : T.Silk Y) (a : ℝ) :=
    ∃ y : S.Silk Y, y.mean = 0 ∧ z = e.pushF y ∧ a = y.pair y
  refine T.quiet_repeat P ?_ _ _ ⟨x, hz, rfl, rfl⟩ (by rwa [← e.mass_eq]) ?_
  · rintro Y _ _ ⟨y,-,rfl,rfl⟩
    exact (e.pair_pushF y y).le
  · rintro Y _ _ ⟨y,hy,rfl,rfl⟩
    refine .inl ⟨_, .refl _, S.blend y y, ?_, ?_, ?_⟩
    · rw [mean_blend, hy, mul_zero, add_zero]
    · rw [pushF_blend, slide_refl]
    · rw [norm_blend, cross_independent, hy, mul_zero, mul_zero, add_zero, e.mass_eq]

end OAI.NumberTheory.Langlands.WireSys
