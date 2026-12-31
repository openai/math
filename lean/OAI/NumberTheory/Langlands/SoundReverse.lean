module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Pricing.Sound
public import OAI.NumberTheory.Langlands.ReverseStrip
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Pricing.Full.SoundFull
import OAI.NumberTheory.Langlands.IndepPair.DegreeReverseSlice
import OAI.NumberTheory.Langlands.ScoreCost

import Mathlib.Tactic.Linarith

/-!
# The reverse criterion provides strip identities
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands

open scoped Ac
universe u

namespace IndepPair

variable {L M N : Type*}
  [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]
  [CompleteLattice N] [Ranked N] [CutOK N]
  {P : IndepPair L M N} {D : Degree L} {E : Degree M} {H : Degree N}
  {x x' : L} {y y' : M}

theorem Reverse.exactAt (h : P.Reverse D E H) (hx : D x ≠ ⊥) (hy : E y ≠ ⊥) :
    H.ExactAt (P.left x) (P.right y) := by
  have hs := (h.sliceLeft le_top hx D.top_ne_bot).right_eq hy
  rw [Degree.slice_apply, val_right_sliceLeft, top_rect, Degree.slice_apply,
    RankIcc.rk_eq, RankIcc.val_top, sup_comm] at hs
  have hx' := h.left_ne_bot hx
  have hy' : H (P.right y) ≠ ⊥ := h.swap.left_ne_bot hy
  have hs' := (H.finite_sup_inf hx' hy').1
  change H (P.left x ⊔ P.right y) + H (P.rect x y) = _
  rw [h.rectRule x y hx hy, h.right_eq hy]
  rw [← H.coe_of_ne_bot hx', ← H.coe_of_ne_bot hs', ← D.coe_of_ne_bot D.top_ne_bot,
      ← D.coe_of_ne_bot hx, ← E.coe_of_ne_bot hy] at hs ⊢
  simp only [← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_eq_coe_iff] at hs ⊢
  linarith only [hs]

theorem Reverse.strip (h : P.Reverse D E H) (hx : D x ≠ ⊥) (hy : E y ≠ ⊥)
    (hxx : x ≤ x') (hyy : y ≤ y') :
    H (P.rect x y' ⊔ P.rect x' y) + H (P.rect x y) =
      H (P.rect x y') + H (P.rect x' y) :=
  strip_of_cylinders (h.exactAt hx hy) (h.left_ne_bot hx) (h.swap.left_ne_bot hy) hxx hyy

end IndepPair

namespace ArithmeticIntersections.Elim.Pricing

open WireSys
variable {C : Ac.{0}} [Tensor C] {S : Symbols C} {W : WireSys C}
  [W.Complete] {P : Pricing S W}
  {D : Ac.{0}} [Tensor D] [Abel D] [Measured D] [TensorMeasured D] [LengthComplete D]
  {F : TFun C D}

theorem Full.sound (h : P.Full) (e : W.EmbOver F (ofCategory D)) (he : e.FrameOnto) :
    P.Sound e he where
  rect x y U V hx hy := by
    rw [← Sb.pair_rect, (h.reverse_framed e he x y).rectRule U V hx hy,
      add_comm, mul_comm (P.framedDegree e he y V)]
    rfl
  strip x y U U' V V' hu hv hx _ hy _ := by
    dsimp only
    simp only [← Sb.pair_rect]
    exact (h.reverse_framed e he x y).strip hx hy hu hv
  dense := h.dense_framed e he
  reverse x y := h.reverse_framed e he x y

end ArithmeticIntersections.Elim.Pricing
end OAI.NumberTheory.Langlands
