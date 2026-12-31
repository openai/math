module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Fee
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Slide
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
import OAI.NumberTheory.Langlands.Mor.TorsionGap

/-!
# Through a step cokernel
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith}

/-- Gap decrement: can only see the increase in toll. -/
lemma zap_gap {X Y Z : R.C} [IsTorsion Y] [IsTorsion Z]
    {f : Mor X Y} {g : Mor Y Z} (zap : f ≫ₐ g = 0)
    {U V : Sb Y} (le : U ≤ V) :
    gap (g.push V) (g.push U) ≤ gap V f.range - gap U f.range := by
  have k : f.range ≤ g.ker := by
    rw [← Mor.pull_bot, ← Mor.push_le_iff, ← Mor.range_seq, zap, Mor.range_zero]
  rw [g.gapT, Mor.pull_push]
  refine (gap_anti_right (sup_le_sup le_rfl k) V).trans ?_
  rw [gap_eq, gap_eq, gap_eq, ← sup_assoc, sup_eq_left.mpr le]
  exact le_of_eq (by abel)

namespace Ladder

variable {L : ℝ} {P : PrimePlaces R} {s : Set Nat.Primes} {B : Box L}
  {D : Ladder P s B}
variable {p : Nat.Primes} {u v w a b : ℝ}
variable {U V : ∀ w, (D.F w).Cut}

namespace Sound

variable (h : D.Sound)
include h

lemma through (hp : p ∈ s) (le : u ≤ w) (ab : a ≤ b)
    {Z : R.C} [IsTorsion Z] {g : Mor (P.reduce p a b (D.F w).obj) Z}
    (zap : (P.reduce p a b).map (D.step p u w) ≫ₐ g = 0)
    {X Y : (D.F w).Cut} (x : (D.F w).Visible X) (y : (D.F w).Visible Y) (xy : X ≤ Y) :
    gap (g.push (P.sp p a b (D.F w) Y)) (g.push (P.sp p a b (D.F w) X)) ≤
      D.fee p u w Y - D.fee p u w X := by
  have := h.places.spec hp
  let c := min a (b - B.upperDepth p (w-u))
  have ca : c ≤ a := min_le_left ..
  have deep : B.upperDepth p (w-u) ≤ b-c := le_sub_comm.mp (min_le_right ..)
  unfold PrimePlaces.sp
  rw [← h.toll_deep hp le deep y, ← h.toll_deep hp le deep x,
    ← (P.spec p).slide_suffix_push_sp ca ab _ Y,
    ← (P.spec p).slide_suffix_push_sp ca ab _ X, ← Mor.seq_push, ← Mor.seq_push]
  apply zap_gap _ ((P.spec p).sp_mono _ _ _ xy)
  rw [← Mor.seq_assoc, (P.place p).slide_nat, Mor.seq_assoc, zap, Mor.seq_zero]

lemma rough_lower (hp : p ∈ s) (le : u ≤ w)
    {X Y : (D.F w).Cut} (x : (D.F w).Visible X) (y : (D.F w).Visible Y) (xy : X ≤ Y) :
    B.lowerDepth p (w-u) * gap Y X ≤ D.fee p u w Y - D.fee p u w X := by
  have := h.places.spec hp
  have nn : 0 ≤ B.lowerDepth p (w-u) :=
    mul_nonneg (le_max_right ..) B.band.lower_pos.le
  apply le_trans _ (h.through hp le nn (g := aid _) ?_ x y xy)
  · unfold PrimePlaces.sp
    rw [Mor.aid_push, Mor.aid_push, gap, gap, inf_eq_right.mpr xy,
      inf_eq_right.mpr ((P.spec p).sp_mono _ _ _ xy),
      Specialization.rk_sp, Specialization.rk_sp, h.places.weight hp,
      width, sub_zero, max_eq_left nn, one_mul, mul_sub]
  · rw [Mor.seq_aid, h.vanishes hp le nn (by simp)]

lemma rough_upper (hp : p ∈ s) (le : u ≤ w) (X Y : (D.F w).Cut) :
    D.fee p u w Y - D.fee p u w X ≤ B.upperDepth p (w-u) * gap Y X := by
  have := h.places.spec hp
  apply le_trans (sub_le_iff_le_add.mpr (gap_triangle ..))
  apply le_trans ((P.spec p).gap_sp_le _ _ _ Y X)
  rw [h.places.weight hp, width, sub_zero, max_eq_left (deep_nn B p le), one_mul]

end Sound

end Ladder

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial
