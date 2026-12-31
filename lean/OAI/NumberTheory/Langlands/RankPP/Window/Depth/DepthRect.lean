module

public import OAI.NumberTheory.Langlands.RankPP.Window
import OAI.NumberTheory.Langlands.RankPP.Window.WindowBasic
import OAI.NumberTheory.Langlands.PP.ArrayMono
import OAI.NumberTheory.Langlands.ObsBasic

@[expose] public section

namespace OAI.NumberTheory.Langlands.RankPP.Window

open ArithmeticIntersections.Packet

variable {R : Type} [CommRing R] [LinearOrder R] [IsOrderedAddMonoid R]
  {S : RawSpace R} {a b : Mat}

/-- Adding depths (P1 stabilization:depth), with a possibly restricted
first-factor ambient for the second target term. -/
theorem Depth.rect {U V W : S.Window}
    (d : U.Depth V W) (hu : U.Rect) (hv : V.Rect)
    {x f p : S.pred a} {y g : S.pred b}
    (hxy : Apart x y) (hfy : Apart f y)
    (hpy : Apart p y) (hpg : Apart p g)
    (hx : x ≤ p) (hf : f ≤ p)
    (i : U.sp x ≤ U.sp f) (j : V.sp y ≤ V.sp g) :
    W.sp (S.rect x y) ≤ W.sp (S.rect f y ⊔ S.rect p g) := by
  rw [← W.gap_eq_zero]
  refine le_antisymm ((d _ _ _).trans ?_) (W.gap_nonneg _ _)
  rw [show U.gap (S.rect x y) (S.rect f y) = 0 from (U.gap_eq_zero _ _).mpr (by
      rw [hu _ _ hxy, hu _ _ hfy]
      exact U.dst.rect_mono i le_rfl), zero_add]
  refine le_of_eq ((V.gap_eq_zero _ _).mpr ?_)
  refine le_trans (V.mono (show _ ≤ S.rect p y from
    sup_le (S.rect_mono hx le_rfl) (S.rect_mono hf le_rfl))) ?_
  rw [hv _ _ hpy, hv _ _ hpg]
  exact V.dst.rect_mono le_rfl j

end OAI.NumberTheory.Langlands.RankPP.Window
