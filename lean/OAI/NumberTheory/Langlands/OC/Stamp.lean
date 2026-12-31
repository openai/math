module

public import OAI.NumberTheory.Langlands.OC.WindowBasic
public import OAI.NumberTheory.Langlands.PlacesBoxBound
import OAI.NumberTheory.Langlands.OC.BudgetApprox

/-!
Window compatibility through common global representatives
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

open scoped Ac
open ArithmeticIntersections


/-- This window map is the reduction (allowing enlargement isomorphic on windows)
of that generic arrow. -/
structure Stamp {R : Arith} (v : R.Place) (a b : ℝ) (A B : R.Bundle)
    (f : Mor (v.reduce a b A.obj) (v.reduce a b B.obj)) (x : Mor A.gen B.gen) : Prop where
  clear : v.Printable A B x
  eq_print : f = v.printMap a b A B x

namespace Stamp
variable {R : Arith} {v w : R.Place} {a b c d : ℝ} {A B : R.Bundle}
  {f : Mor (v.reduce a b A.obj) (v.reduce a b B.obj)}
  {g : Mor (w.reduce c d A.obj) (w.reduce c d B.obj)}
  {x : Mor A.gen B.gen} (h : Stamp v a b A B f x)
include h

theorem square (C : R.Bundle) {i : Mor B.obj C.obj} {j : Mor A.obj C.obj}
    (hs : x ≫ₐ B.map C i = A.map C j) :
    f ≫ₐ (v.reduce a b).map i = (v.reduce a b).map j := by
  rw [h.eq_print, h.clear.print_square _ _ _ hs]

theorem bridge (k : Stamp w c d A B g x) (p : Mor (v.window a b) (w.window c d)) :
    f ≫ₐ B.obj ◁ₐ p = A.obj ◁ₐ p ≫ₐ g := by
  obtain ⟨C,i,j,_,hi,s⟩ := k.clear.present
  have nat {X : R.C} (e : Mor X C.obj) :
      X ◁ₐ p ≫ₐ (w.reduce c d).map e = (v.reduce a b).map e ≫ₐ C.obj ◁ₐ p := by
    rw [v.reduce_map, w.reduce_map, wl_seq_wr, wr_seq_wl]
  rw [← (hi c d).monic.cancel, Mor.seq_assoc, Mor.seq_assoc, k.square _ s,
    nat i, nat j, ← Mor.seq_assoc, h.square _ s]

end Stamp

theorem Mat.fine_approx [AdeleBoxBound] {s : Scale} {F : LField} {v : Place F}
    {X Y : Space s} {M : Mat X Y v.Comp}
    (g : X.grade = Y.grade) (hm : M.AtMost 0) (c : ℝ) :
    ∃ N : Mat X Y F, N.Admissible ∧ (M - N.atPlace v).AtMost c := by
  obtain ⟨N,_,hN,_,e⟩ := approx_one g v hm c
  exact ⟨N,hN.admissible,by simpa only [neg_sub] using e.neg⟩

namespace Realization

variable {s : Scale} {B : Base} (r : Realization s B)
  {F : LField} {v : Place F} (X Y : Wire s)
  {M : Mat X.space Y.space v.Comp} {a b : ℝ}
variable [PathAPI] [WinAPI]

theorem stamp (hm : M.AtMost 0)
    {N : Mat X.space Y.space F} (hN : N.Admissible)
    (e : (M - N.atPlace v).AtMost (-Arith.width a b)) :
    Stamp (B.place F v) a b (r.obj X) (r.obj Y) (r.win v a b X Y M) (r.map X Y N) := by
  have hz : -Arith.width a b ≤ 0 := by simp [Arith.width]
  have hp := r.printable X Y hN (v := v) (by
    simpa only [neg_sub, sub_add_cancel] using ((e.mono hz).neg.add hm))
  exact ⟨hp,WinSpec.eq_print r X Y ((r.win_law v a b).spec _ _ hN.grade hm) hN hp e⟩

/-- Compatibility on different windows in the same place, e.g. subdivision,
or window slide/translation where implemented by a window map. -/
theorem win_bridge [AdeleBoxBound] (g : X.space.grade = Y.space.grade)
    (hm : M.AtMost 0) {c d} (p : Mor ((B.place F v).window a b) ((B.place F v).window c d)) :
    r.win v a b X Y M ≫ₐ (r.obj Y).obj ◁ₐ p =
    (r.obj X).obj ◁ₐ p ≫ₐ r.win v c d X Y M := by
  obtain ⟨N,hN,e⟩ := Mat.fine_approx g hm (min (-Arith.width a b) (-Arith.width c d))
  exact (r.stamp X Y hm hN (e.mono (min_le_left ..))).bridge
    (r.stamp X Y hm hN (e.mono (min_le_right ..))) p

end Realization
end OAI.NumberTheory.Langlands.OC
