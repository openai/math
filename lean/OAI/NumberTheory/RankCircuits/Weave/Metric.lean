/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Weave.Rate
public import OAI.NumberTheory.RankCircuits.Weave.Tail
public import OAI.NumberTheory.RankCircuits.SQ.RawPts

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096


namespace Station
open Params Chassis Sheets Plates Trial Factory
open HX.Obj

variable (z : Station) {s : Slot}

theorem weave_shift (X : (z.X s).Flag) (a : ℝˢ) (m : z.G.Mod a) :
    z.weave s (X.shift a m) = (z.weave s X).shift a m :=
  (z.weaver s).map_shift ..

variable {z}

namespace WeftOK
variable (hw : z.WeftOK s)
include hw

omit hw in
theorem ratio_one : 1 ≤ z.G.res (s.b/s.a) := by
  rtrop [show 1 ≤ s.b/s.a by exact (one_le_div s.a_pos).mpr (by trop)]

omit hw in
theorem ratio_two : z.G.res (s.b/s.a) ≤ 2 := by
  rtrop [show s.b/s.a ≤ 2 by exact (div_le_iff₀ s.a_pos).mpr s.b_le]

variable (X Y : (z.X s).Flag)

theorem nowe (x : z.G.R) :
    (z.weave s X).nowe (z.weave s Y) x ≤ z.G.res (s.b/s.a) * X.nowe Y x ∧
    X.nowe Y x ≤ z.G.res (s.b/s.a) * (z.weave s X).nowe (z.weave s Y) x := by
  rw [Flag.nowe_eq,Flag.nowe_eq,Flag.owe_eq_val,Flag.owe_eq_val,← weave_shift]
  refine hw.compare (Flag.over_nonneg ..) ?_ ?_
  · layer t; exact (z.weaver_leak_bounds hw.1 ..).1
  · layer t; exact (z.weaver_leak_bounds hw.1 ..).2

theorem ntail_sq (x : z.G.R) :
    (z.weave s X).ntail (z.weave s Y) x ^ 2 ≤ z.G.res (s.b/s.a) * X.ntail Y x ^ 2 ∧
    X.ntail Y x ^ 2 ≤ z.G.res (s.b/s.a) * (z.weave s X).ntail (z.weave s Y) x ^ 2 := by
  constructor <;> apply Arena.Pt.tail_sq_le_of_owe_le_mul _ _ _ _
    (le_trans zero_le_one ratio_one)
  · exact fun _ _ => (hw.nowe X Y _).1
  · exact fun _ _ => (hw.nowe X Y _).2

theorem nd_sq :
    (z.weave s X).nd (z.weave s Y) ^ 2 ≤ z.G.res (s.b/s.a) * X.nd Y ^ 2 ∧
    X.nd Y ^ 2 ≤ z.G.res (s.b/s.a) * (z.weave s X).nd (z.weave s Y) ^ 2 := by
  constructor <;> apply Arena.Pt.d_sq_le_of_owe_le_mul _ _ _ _
    (le_trans zero_le_one ratio_one)
  · exact fun _ _ => (hw.nowe X Y _).1
  · exact fun _ _ => (hw.nowe Y X _).1
  · exact fun _ _ => (hw.nowe X Y _).2
  · exact fun _ _ => (hw.nowe Y X _).2

theorem nd :
    (z.weave s X).nd (z.weave s Y) ≤ z.G.res (s.b/s.a) * X.nd Y ∧
    X.nd Y ≤ z.G.res (s.b/s.a) * (z.weave s X).nd (z.weave s Y) := by
  have r : 1 ≤ z.G.res (s.b/s.a) := ratio_one
  have e := hw.nd_sq X Y
  constructor <;> cash

theorem nd₁ :
    (z.weave s X).nd₁ (z.weave s Y) ≤ z.G.res (s.b/s.a) * X.nd₁ Y ∧
    X.nd₁ Y ≤ z.G.res (s.b/s.a) * (z.weave s X).nd₁ (z.weave s Y) := by
  unfold Flag.nd₁ Arena.Pt.d₁
  constructor <;> rw [mul_add]
  · exact add_le_add (hw.nowe X Y _).1 (hw.nowe Y X _).1
  · exact add_le_add (hw.nowe X Y _).2 (hw.nowe Y X _).2

omit hw in
theorem abs_ratio {x y : z.G.R} (h : x ≤ z.G.res (s.b/s.a) * y ∧ y ≤ z.G.res (s.b/s.a) * x) :
    |x-y| ≤ (z.G.res (s.b/s.a) - 1) * y := by
  rcases le_total x y with e|e
  · cash [show 1 ≤ z.G.res (s.b/s.a) from ratio_one]
  · cash

theorem abs_nowe (a : z.G.R) :
    |(z.weave s X).nowe (z.weave s Y) a - X.nowe Y a| ≤
      (z.G.res (s.b/s.a) - 1) * X.nowe Y a := abs_ratio (hw.nowe ..)

theorem abs_ntr :
    |((z.weave s X).ntr - (z.weave s Y).ntr) - (X.ntr - Y.ntr)| ≤
      (z.G.res (s.b/s.a) - 1) * X.nd₁ Y := by
  have t₁ := Arena.Pt.owe_neg X.unitPt Y.unitPt 0
  have t₂ := Arena.Pt.owe_neg (z.weave s X).unitPt (z.weave s Y).unitPt 0
  simp only [neg_zero,zero_mul,add_zero] at t₁ t₂
  unfold Flag.ntr
  rw [← t₂,← t₁,sub_sub_sub_comm]
  unfold Flag.nd₁ Arena.Pt.d₁
  rw [mul_add]
  exact (abs_sub _ _).trans (add_le_add (hw.abs_nowe X Y 0) (hw.abs_nowe Y X 0))

theorem unit_mass :
    (z.weft s).unitView.mass = 1 := by
  rw [mass_unitView,hw.unit_weft,div_self hw.pos_weft.ne']

end WeftOK
end Station
end OAI.NumberTheory.RankCircuits.Square
