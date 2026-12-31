module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Book
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ChargeTensorNeutral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ExchangeSum

/-!
# Tensor arithmetic of books
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac Workshop
open ArithmeticIntersections FundamentalCurve

variable [Kit] {B : Base} [B.Valid] {T : Tower B} {A : T.Atlas}
  (r : Reed A) [r.Valid] {X : B.R.N}

open Arith Bundle

variable {Y : B.R.N}

theorem book_cut (x : (duo T).pred X) :
    r.book X x = (r.M.bundle X).d (r.M.cut x) := rfl

theorem book_iso (e : IsoA X Y) (x : (duo T).pred X) :
    r.book Y ((duo T).map e.hom x) = r.book X x := by
  rw [book_cut,r.M.cut_map]
  exact d_map_iso _ _ (r.M.isoObj e) _

theorem book_rect (x : (duo T).pred X) (y : (duo T).pred Y) :
    r.book _ ((duo T).ten.rect x y) =
      r.book _ x * ↑(rk y) + r.book _ y * ↑(rk x) := by
  rw [book_cut, r.M.cut_rect]
  refine (d_map_iso _ _ (r.M.mulObj X Y) _).trans ?_
  rw [d_tensor_all, r.rk_pred, r.rk_pred]
  rfl

variable [House T]

theorem book_top : r.book X ⊤ = 0 := by
  rw [book_apply, T.d_eq_zero]
  exact (T.const r.y).top

theorem book_total : (r.book X).total = 0 := by
  rw [Degree.total, book_top, EReal.toReal_zero]

theorem book_cyl {Y : B.R.N} (h : (duo T).mass Y = 1) (x : (duo T).pred X) :
    r.book _ ((duo T).ten.cyl Y x) = r.book X x := by
  rw [← (duo T).ten.rect_top, book_rect, (duo T).rk_top, h, EReal.coe_one,
    mul_one, book_top, zero_mul, add_zero]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
