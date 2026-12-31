module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Paint
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tint.Apart.TintCRT
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tint.TintPlace
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithFormBounds

/-!
# Properties of tuple losses
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

open Tint

variable {R : Arith}

theorem deg_add_unit (a b : R.UnitForm) : (a+b).deg = a.deg + b.deg := by
  simpa [add_comm] using Form.deg_vadd_unit a b

theorem deg_zero_unit : (0 : R.UnitForm).deg = 0 := by
  have h := deg_add_unit (0 : R.UnitForm) 0
  rw [add_zero] at h
  linarith

def weight (R : Arith) : R.UnitForm →+ ℝ where
  toFun := Form.deg
  map_zero' := deg_zero_unit
  map_add' := deg_add_unit

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {J : Type} [Finite J] {y : J}

variable {e : T.Active y} (d : e.Diagonal)

attribute [local instance] sideFin

theorem pigment_le (f : Paint T y) : pigment d f ≤ 0 :=
  Finset.sum_nonpos (fun i _ => (d.lines i.1 i.2).negative_le _)

theorem deg_pigment (f : Paint T y) : (pigment d f).deg = -cost f := by
  change weight _ (∑ _, _) = -∑ _, _
  rw [map_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun i _ => (d.lines i.1 i.2).deg_negative _)

theorem pigment_add (f g : Paint T y) :
    pigment d (f+g) = pigment d f + pigment d g := by
  unfold pigment
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => (d.lines i.1 i.2).negative_add _ _)


theorem negative_trivial (i : Side y) (p : Profile T.K) (hp : ¬0 < p.mass) :
    d.negative i.1 i.2 p = 0 := by
  rcases ((d.lines i.1 i.2).negative_le p).eq_or_lt with h|h
  · exact h
  have k := Form.deg_lt_of_lt h
  rw [Lines.deg_negative, deg_zero_unit] at k
  linarith

variable [d.Good]

theorem apart_cross {i j : Side y} (hne : i ≠ j) (p q : Profile T.K) :
    Apart (d.negative i.1 i.2 p) (d.negative j.1 j.2 q) := by
  by_cases hp : 0 < p.mass
  · by_cases hq : 0 < q.mass
    · exact (coprime_iff _ _).mp
        (Active.Diagonal.Good.cross (fun h => hne (Subtype.ext h)) i.2 j.2 p hp q hq)
        _ _ (by norm_num) (by norm_num)
    · rw [negative_trivial d j q hq]
      exact .trivial ((d.lines i.1 i.2).negative_le p)
  · rw [negative_trivial d i p hp]
    exact (Apart.trivial ((d.lines j.1 j.2).negative_le q)).symm

theorem apart_rest (f : Paint T y) (s : Finset (Side y)) {i} (hi : i ∉ s) :
    Apart (d.negative i.1 i.2 (f i)) (∑ j ∈ s, d.negative j.1 j.2 (f j)) :=
  Apart.sum_right ((d.lines i.1 i.2).negative_le _) _ _
    (fun j hj => apart_cross d (by rintro rfl; contradiction) _ _)

end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
