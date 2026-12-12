module

public import OAI.NumberTheory.Vojta.Unbounded.Four.MarkedDivisor
public import OAI.NumberTheory.Vojta.Unbounded.Four.FunctionField.DivisorBounds
import OAI.NumberTheory.Vojta.Unbounded.Four.MarkCount
import OAI.NumberTheory.Vojta.Unbounded.Four.FunctionField.Fiber
import OAI.NumberTheory.Vojta.Unbounded.Four.ReducedDivisor
import OAI.NumberTheory.Vojta.Unbounded.Four.Sufficiency.Preimages

/-!
# Marked triple for the sufficiency proof

Turn the numerical bound of `Sufficiency.Preimages` into the needed divisor statement.
-/

namespace OAI.NumberTheory.Vojta.Unbounded.Four

open Polynomial

variable {F : Type} [Field F] [Algebra K F] [IsCurve F] [FunctionFieldTheory]

private def abc (x : F) := ![-x, x - 1, 1]

private theorem lineDiv_abc {x : F} (hx : x - 1 ≠ 0) :
    lineDiv (abc x) = poles x := by
  ext P
  have lo := neg_ord_le_lineDiv (abc x) P
  have hi := exists_neg_ord_eq_lineDiv (abc x) P
  have ord := P.min_ord_sub_le hx
  rw [poles_apply]
  simp [abc, Fin.forall_fin_succ, Fin.exists_fin_succ] at lo hi ord ⊢
  omega

private theorem marks_abc {x : F} (hx : x ≠ 0) (hy : x - 1 ≠ 0) :
    marks (abc x) =
      {P | P.value x ∈ ({some 0, some 1, none} : Set _)} := by
  ext P
  rw [mem_marks_iff, lineDiv_abc hy, poles_apply]
  simp [abc, Fin.exists_fin_succ, P.value_eq_iff_van,
    P.van_iff hx, P.van_iff hy]
  omega

public theorem exists_marked_triple {ι : Type} [Finite ι] [Nonempty ι] (z : ι → F) :
    ∃ (t : Fin 3 → F) (V : Divisor F),
      (∀ i, t i ≠ 0) ∧ ∑ i, t i = 0 ∧ 0 ≤ V ∧ marks t ⊆ marks z ∪ V.support ∧
      2 * (genus F : ℤ) - 2 + (marks z).ncard ≤ deg (lineDiv t) - deg V := by
  obtain ⟨x, hx⟩ := exists_nonconstant F
  obtain ⟨f, hf, h⟩ := counted_pullback hx hx.ncard_fiber_le (marks_finite z)
  have hy := hx.aeval hf
  have hy1 : aeval x f - 1 ≠ 0 := by simpa using (hy.sub_algebraMap 1).ne_zero
  have eq := marks_abc hy.ne_zero hy1
  simp only [Place.value_aeval _ x hf] at eq
  rw [← eq] at h
  obtain ⟨hs, hc⟩ := h
  have hm := marks_finite (abc (aeval x f))
  have he := hm.sdiff (t := marks z)
  refine ⟨abc (aeval x f), reduced he.toFinset, ?_, ?_, reduced_nonneg _, ?_, ?_⟩
  · simp [abc, Fin.forall_fin_succ, hy.ne_zero, hy1]
  · simp [abc, Fin.sum_univ_three, add_assoc]
  · rw [support_reduced, Set.Finite.coe_toFinset, Set.union_sdiff_cancel hs]
  · rw [deg_reduced, ← Set.ncard_eq_toFinset_card _ he, Set.cast_ncard_sdiff hs hm,
      lineDiv_abc hy1, deg_poles, fdeg_aeval, Nat.cast_mul]
    omega

end OAI.NumberTheory.Vojta.Unbounded.Four
