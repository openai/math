module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Pigment
public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Pattern.PatternWeight

/-!
# Signed diagonal paths
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {J : Type} [Finite J] {y : J}
    {e : T.Active y} (d : e.Diagonal) (p q : Pattern T y)

attribute [local instance] sideFin

theorem witnessLine_nonpos {p : Pattern T y} (h : p ≤ 0) :
    witnessLine d p = pigment d p.loss := by
  rw [witnessLine, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have h0 : p.gain i = 0 := by ext a; exact sup_eq_right.mpr (h i a)
  rw [h0, Lines.zero, zero_add]

theorem witnessLine_zero : witnessLine d 0 = 0 := by
  rw [witnessLine_nonpos d le_rfl, pigment]
  apply Finset.sum_eq_zero
  intro i _
  have e : (0 : Pattern T y).loss i = 0 := by ext; simp
  rw [e]
  exact (d.lines _ _).negative_zero

private theorem diff_eq (i : Side y) (G H : Profile T.K)
    (h : p.gain i + H = G + p.loss i) :
    (d.lines i.1 i.2).path (p.gain i) 1 + d.negative i.1 i.2 (p.loss i) =
      (d.lines i.1 i.2).path G 1 + d.negative i.1 i.2 H := by
  let l := d.lines i.1 i.2
  calc
    _ = (l.path (p.gain i) 1 + l.path H 1) +
        (l.path (p.loss i) (-1) + l.path H (-1)) := by
      rw [add_add_add_comm, l.path_opposite, add_zero]
      rfl
    _ = _ := by
      rw [← l.add, h, l.add, add_assoc, ← add_assoc (l.path (p.loss i) 1), l.path_opposite,
        zero_add]
      rfl

theorem witnessLine_add :
    witnessLine d (p+q) = witnessLine d p + witnessLine d q := by
  simp only [witnessLine, finsum_eq_sum_of_fintype, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  let l := d.lines i.1 i.2
  rw [diff_eq d _ i (p.gain i + q.gain i) (p.loss i + q.loss i)]
  · unfold Active.Diagonal.negative
    rw [l.add, l.negative_add, add_add_add_comm]
  · ext a
    simp only [Profile.add_apply]
    have h := (p+q).val_diff i a
    rw [Pattern.add_val] at h
    linarith [p.val_diff i a, q.val_diff i a]

theorem deg_witnessLine : (witnessLine d p).deg = p.weight := by
  change weight _ _ = _
  rw [witnessLine, Pattern.weight, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [p.integral_val]
  change Form.deg _ = _
  rw [deg_add_unit, Lines.deg, Lines.deg_negative, mul_one]
  rfl
end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
