module

public import OAI.NumberTheory.ShaFiniteness.Rebuild.Interval
public import OAI.NumberTheory.ShaFiniteness.FS.Heavy

/-!
# Bin section lengths and objective

Even after further moves we have:

* Low endpoint continues to optimize at original delay.
* High endpoint optimizes at its delay plus total new cost.

This makes relative section profiles exact. For any nonnegative width,
the objective attains the full section length in the bin.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR Filter Topology
open OAI.NumberTheory.RankCircuits.Square (Stamp)

variable {D : Script} [TapeTheory]

namespace FS.Bin

variable {S : FS D} (b : S.Bin)

@[simp] theorem score_lo (B) : b.score B b.lo = 0 := by simp [score]

theorem score_hi_nil : -(b.δ * b.mass) ≤ b.score [] b.hi := by
  simp only [score,mass,wt,List.nil_append]
  linear_combination b.opt_hi.bound b.fine_lo.small

variable {b} {X Y : S.tape.Cut} {B : S.tape.Hist} {m : Move D.K S.tape.Cut}

theorem Fine.score_nil_nonpos (hx : b.Fine X) : b.score [] X ≤ 0 := by
  simp only [score,wt,List.nil_append]
  linear_combination b.opt_lo.bound hx.cut.small

theorem Good.score_le (hx : b.Good X) (B) : b.score B X ≤ b.score [] X :=
  add_le_add (S.tape.rel_deg_append_le b.fine_lo.adm hx.cut.adm hx.lo B b.H) le_rfl

theorem Fine.score_nonpos (hx : b.Fine X) (B) : b.score B X ≤ 0 :=
  (hx.good.score_le B).trans hx.score_nil_nonpos

theorem Good.score_lower (hx : b.Good X) (B : S.tape.Hist) :
    b.score [] X - B.cost * b.wt X ≤ b.score B X := by
  simp only [score,wt,List.nil_append]
  linear_combination S.tape.le_rel_deg_append b.fine_lo.adm hx.cut.adm hx.lo B b.H


theorem score_hi_cons (hm : b.Good m.X) (B) :
    b.score (m :: B) b.hi = b.score B b.hi - m.cost * (b.mass - b.wt m.X) := by
  unfold score mass wt
  rw [List.cons_append,S.tape.deg_cons_of_le b.fine_lo.adm hm.cut.adm hm.lo,
      S.tape.deg_cons_of_ge b.fine_hi.adm hm.cut.adm hm.hi]
  ring

theorem count_nonneg (hx : b.lo ≤ X) (B w) : 0 ≤ b.count B X w :=
  sub_nonneg.mpr (len_mono (S.tape.sec_mono _ hx _))

theorem count_le_value (hx : X ≤ b.hi) (B w) : b.count B X w ≤ b.value B w :=
  sub_le_sub (len_mono (S.tape.sec_mono _ hx _)) le_rfl

variable (b) in
theorem value_nonneg (B w) : 0 ≤ b.value B w := count_nonneg b.le B w

namespace Valid

variable (k : b.Valid B) {v w : ℝ}
include k

theorem opt_lo : S.tape.Opt (B ++ b.H) b.a b.lo := by
  induction B with
  | nil => exact b.opt_lo
  | cons m B ih =>
    rw [List.cons_append]
    exact (ih k.tail).cons_le k.head.cut.adm k.head.lo

theorem opt_hi : S.tape.Opt (B ++ b.H) (b.a + b.δ + B.cost) b.hi := by
  induction B with
  | nil => simpa using b.opt_hi
  | cons m B ih =>
    rw [List.cons_append,History.cost_cons,add_comm m.cost,← add_assoc]
    exact (ih k.tail).cons_ge k.head.cut.adm k.head.hi


theorem sec_lo : S.tape.sec (B ++ b.H) b.lo = S.tape.sec b.H b.lo := by
  induction B with
  | nil => rfl
  | cons m B ih =>
    rw [List.cons_append,S.tape.sec_cons_of_le k.head.cut.small k.head.lo,ih k.tail]

theorem count_zero (hx : b.lo ≤ X) (hw : w ≤ 0) : b.count B X w = 0 := by
  refine le_antisymm ?_ (count_nonneg hx B w)
  rw [count,k.opt_lo.sec_eq (by linarith : b.a + w ≤ b.a)]
  exact sub_nonpos.mpr (len_mono (S.tape.sec_le_sol ..))

theorem count_slope (hx : b.Fine X) (hv : 0 ≤ v) (h : v ≤ w) :
    b.count B X w ≤ b.count B X v + (w - v) * b.wt X := by
  rw [count,count,wt,k.opt_lo.len_sec (w:=b.a+w) (by linarith),
    k.opt_lo.len_sec (w:=b.a+v) (by linarith)]
  linear_combination S.tape.len_sec_le (B ++ b.H) hx.cut.small (add_le_add le_rfl h :
    b.a + v ≤ b.a + w)

theorem count_upper (hx : b.Fine X) (w) : b.count B X w ≤ max w 0 * b.wt X := by
  rcases le_total 0 w with h|h
  · simpa [max_eq_left h,k.count_zero hx.lo le_rfl] using k.count_slope hx le_rfl h
  · rw [k.count_zero hx.lo h,max_eq_right h,zero_mul]


theorem count_lower (hx : b.Fine X) (w) :
    b.score B X + max w 0 * b.wt X ≤ b.count B X w := by
  rcases le_total 0 w with h|h
  · unfold score wt
    rw [max_eq_left h,count,k.opt_lo.len_sec (w:=b.a+w) (by linarith)]
    linear_combination S.tape.le_len_sec (B ++ b.H) hx.cut.small (b.a+w)
  · rw [max_eq_right h,zero_mul,add_zero]
    exact (hx.score_nonpos B).trans (count_nonneg hx.lo B w)

theorem value_upper (w) : b.value B w ≤ max w 0 * b.mass :=
  k.count_upper b.fine_high w

theorem value_zero (hw : w ≤ 0) : b.value B w = 0 :=
  k.count_zero b.le hw

theorem value_final (hw : b.δ + B.cost ≤ w) :
    b.value B w = b.score B b.hi + w * b.mass := by
  have : 0 ≤ w := (add_nonneg b.δ_nonneg B.cost_nonneg).trans hw
  unfold value count score mass wt
  rw [k.opt_hi.len_sec (w:=b.a+w) (by linarith),k.opt_lo.len_sec (w:=b.a+w) (by linarith)]
  ring

/-- An attaining bin cut with all numerator sections at this width. -/
theorem hit (hw : 0 ≤ w) :
    ∃ X, b.Fine X ∧ b.value B w = b.score B X + w * b.wt X ∧
      S.tape.sec (B ++ b.H) X (b.a+w) = S.tape.sec (B ++ b.H) b.hi (b.a+w) := by
  rcases le_or_gt (b.δ + B.cost) w with h|h
  · exact ⟨_,b.fine_high,k.value_final h,rfl⟩

  · have l : b.a ≤ b.a+w := by linarith
    have u : b.a+w < b.a + b.δ + B.cost := by linarith
    refine ⟨_,⟨k.opt_lo.le_hn.trans (S.tape.hn_mono _ l),k.opt_hi.hn_le u,
      k.append.fine_hn _⟩,?_,?_⟩
    · rw [value,count,k.opt_hi.sec_eq u.le,k.opt_lo.len_sec l,
        ← (S.tape.opt_hn _ _).eq,score,wt]
      ring
    · rw [k.opt_hi.sec_eq u.le,(S.tape.opt_hn _ _).sec_eq le_rfl]

end Valid

variable (b) in
theorem value_nil_lower (w) :
    max w 0 * b.mass - b.δ * b.mass ≤ b.value [] w := by
  rw [sub_eq_neg_add]
  exact (add_le_add b.score_hi_nil le_rfl).trans (b.valid_nil.count_lower b.fine_high w)

end FS.Bin
end OAI.NumberTheory.ShaFiniteness
