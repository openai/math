/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Weave.Metric
public import OAI.NumberTheory.RankCircuits.Flags.Move

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096


namespace Station
open Params Chassis Sheets Plates Trial Factory
open HX.Obj
variable {z : Station} {s : Slot}
variable (hs : z.Live s)
variable (i : (z.X s).Aut)
variable (hi : ∀ a : ℝˢ, (z.rad s a).comp i.hom = i.hom.comp (z.rad s a))
include hs hi

theorem equiv_weaver (U : (z.X s).Sub) :
    (z.weaver s (i.image U)).dim = (z.weaver s U).dim := by
  apply mul_left_cancel₀ (weftRate_pos hs).ne'
  rw [weaver_dim z hs,weaver_dim z hs]
  have e x : ((z.rad s x).image (i.image U)).dim = ((z.rad s x).image U).dim := by
    rw [← Hom.image_comp,hi,Hom.image_comp,i.dim_image]
  simp only [RadialView.hl,e]

theorem equiv_weaver_leak (U V : (z.X s).Sub) :
    (z.weaver s (i.image U)).leak (z.weaver s (i.image V)) =
      (z.weaver s U).leak (z.weaver s V) := by
  rw [Sub.leak_eq,Sub.leak_eq,← weaver_sup,← weaver_sup,← Hom.image_sup,
    equiv_weaver hs i hi,equiv_weaver hs i hi]

variable (X Y : (z.X s).Flag)
theorem equiv_weave_nowe (x : z.G.R) :
    (z.weave s (i.move X)).nowe (z.weave s (i.move Y)) x =
    (z.weave s X).nowe (z.weave s Y) x := by
  rw [Flag.nowe_eq,Flag.nowe_eq,Flag.owe_eq_val,Flag.owe_eq_val,
    ← weave_shift,← weave_shift,← Iso.move_shift]
  congr 1
  layer t; exact equiv_weaver_leak hs i hi _ _

theorem equiv_weave_nd :
    (z.weave s (i.move X)).nd (z.weave s (i.move Y)) =
      (z.weave s X).nd (z.weave s Y) := by
  apply le_antisymm <;> apply Arena.Pt.d_le_of_owe_le
  · exact fun _ _ => (equiv_weave_nowe hs i hi X Y _).le
  · exact fun _ _ => (equiv_weave_nowe hs i hi Y X _).le
  · exact fun _ _ => (equiv_weave_nowe hs i hi X Y _).ge
  · exact fun _ _ => (equiv_weave_nowe hs i hi Y X _).ge

theorem equiv_weave_nd₁ :
    (z.weave s (i.move X)).nd₁ (z.weave s (i.move Y)) =
      (z.weave s X).nd₁ (z.weave s Y) := by
  exact congrArg₂ (·+·) (equiv_weave_nowe hs i hi X Y 0) (equiv_weave_nowe hs i hi Y X 0)

theorem equiv_weave_ntr :
    (z.weave s (i.move X)).ntr = (z.weave s X).ntr := by
  rw [Flag.ntr_eq,Flag.ntr_eq]
  congr 1
  layer t
  rw [cut_weave,cut_weave,Iso.cut_move,equiv_weaver hs i hi]

end Station
end OAI.NumberTheory.RankCircuits.Square
