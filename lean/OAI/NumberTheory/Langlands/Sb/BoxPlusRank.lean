module

import OAI.Combinatorics.Langlands.GapInf
public import OAI.NumberTheory.Langlands.Sb.BoxPlus
public import OAI.NumberTheory.Langlands.TensorMeasured
public import OAI.NumberTheory.Langlands.TensorSbBasic
public import OAI.NumberTheory.Langlands.Sb.SbPairTensor
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.AFBasic
public import OAI.Combinatorics.Langlands.GapSup
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Boxes and rank in tensor-measured categories

Rectangle = tensor / meet of cylinders; BoxPlus = join of cylinders.
Rank and gap calculations, finite meets in one argument commute with BoxPlus.
-/

public section

namespace OAI.NumberTheory.Langlands.Sb

open scoped Ac

variable {C : Ac} [Abel C] [Tensor C] {X Y : C}

variable (U U' : Sb X) (V V' : Sb Y)

theorem boxPlus_mono {U U' : Sb X} {V V' : Sb Y} (hu : U ≤ U') (hv : V ≤ V') :
    U.boxPlus V ≤ U'.boxPlus V' :=
  sup_le_sup ((tRight Y).sub_mono hu) ((tLeft X).sub_mono hv)

theorem boxPlus_bot : U.boxPlus (⊥ : Sb Y) = (tRight Y).sub U := by simp [boxPlus]
theorem bot_boxPlus : (⊥ : Sb X).boxPlus V = (tLeft X).sub V := by simp [boxPlus]

@[simp] theorem boxPlus_top : U.boxPlus (⊤ : Sb Y) = ⊤ := by simp [boxPlus]
@[simp] theorem top_boxPlus : (⊤ : Sb X).boxPlus V = ⊤ := by simp [boxPlus]

theorem braid_push_boxPlus :
    (tBraid X Y).hom.push (U.boxPlus V) = V.boxPlus U := by
  rw [boxPlus, Mor.push_sup, ← tensor_top, ← top_tensor,
    braid_push_tensor, braid_push_tensor, top_tensor, tensor_top, sup_comm]
  rfl

section
variable [TensorRightExact C]

theorem boxPlus_sup_both :
    (U ⊔ U').boxPlus (V ⊔ V') = U.boxPlus V ⊔ U'.boxPlus V' := by
  rw [boxPlus, (tRight_rightExact _).sub_sup, (tLeft_rightExact _).sub_sup,
    sup_sup_sup_comm]
  rfl

theorem boxPlus_sup : U.boxPlus (V ⊔ V') = U.boxPlus V ⊔ U.boxPlus V' := by
  rw [← boxPlus_sup_both, sup_idem]

theorem sup_boxPlus : (U ⊔ U').boxPlus V = U.boxPlus V ⊔ U'.boxPlus V := by
  rw [← boxPlus_sup_both, sup_idem]

end

variable [Measured C] [TensorMeasured C]

theorem rk_tRight_sub : rk ((tRight Y).sub U) = rk U * len C Y := by
  rw [← tensor_top, rk_tensor, rk_top]

theorem rk_tLeft_sub : rk ((tLeft X).sub V) = len C X * rk V := by
  rw [← top_tensor, rk_tensor, rk_top]

theorem rk_boxPlus :
    rk (U.boxPlus V) = rk U * len C Y + len C X * rk V - rk U * rk V := by
  apply eq_sub_of_add_eq
  rw [boxPlus, ← rk_tensor, tensor_eq_inf,
    rk_sup_add_rk_inf, rk_tRight_sub, rk_tLeft_sub]

theorem gap_boxPlus_left :
    gap (U.boxPlus V) (U'.boxPlus V) = gap U U' * (len C Y - rk V) := by
  rw [gap_eq, gap_eq, ← sup_boxPlus, rk_boxPlus, rk_boxPlus]
  ring

theorem gap_boxPlus_right :
    gap (U.boxPlus V) (U.boxPlus V') = (len C X - rk U) * gap V V' := by
  rw [gap_eq, gap_eq, ← boxPlus_sup, rk_boxPlus, rk_boxPlus]
  ring

theorem gap_tRight_sub_boxPlus :
    gap ((tRight Y).sub U) (U'.boxPlus V) = gap U U' * (len C Y - rk V) := by
  rw [← gap_boxPlus_left, gap_eq, gap_eq, ← boxPlus_bot, ← boxPlus_sup_both, ← sup_boxPlus,
    bot_sup_eq]

theorem gap_tLeft_sub_boxPlus :
    gap ((tLeft X).sub V) (U.boxPlus V') = (len C X - rk U) * gap V V' := by
  rw [← gap_boxPlus_right, gap_eq, gap_eq, ← bot_boxPlus, ← boxPlus_sup_both, ← boxPlus_sup,
    bot_sup_eq]

theorem gap_boxPlus_tLeft_sub :
    gap (U.boxPlus V) ((tLeft X).sub V) = rk U * (len C Y - rk V) := by
  rw [← bot_boxPlus, gap_boxPlus_left, gap_eq, sup_bot_eq, Sb.rk_bot, sub_zero]

theorem gap_boxPlus_tRight_sub :
    gap (U.boxPlus V) ((tRight Y).sub U) = (len C X - rk U) * rk V := by
  rw [← boxPlus_bot, gap_boxPlus_right, gap_eq, sup_bot_eq, Sb.rk_bot, sub_zero]

theorem inf_boxPlus :
    (U ⊓ U').boxPlus V = U.boxPlus V ⊓ U'.boxPlus V := by
  have hu := boxPlus_mono (inf_le_left (a := U) (b := U')) (le_refl V)
  apply eq_of_le_of_rk_ge (le_inf hu (boxPlus_mono inf_le_right le_rfl))
  have hg : gap (U.boxPlus V) (U'.boxPlus V) = gap (U.boxPlus V) ((U ⊓ U').boxPlus V) := by
    rw [gap_boxPlus_left, gap_boxPlus_left, gap, gap, ← inf_assoc, inf_idem]
  rw [gap, gap, inf_eq_right.mpr hu, sub_right_inj] at hg
  exact hg.le

theorem boxPlus_inf :
    U.boxPlus (V ⊓ V') = U.boxPlus V ⊓ U.boxPlus V' := by
  have hu := boxPlus_mono (le_refl U) (inf_le_left (a := V) (b := V'))
  apply eq_of_le_of_rk_ge (le_inf hu (boxPlus_mono le_rfl inf_le_right))
  have hg : gap (U.boxPlus V) (U.boxPlus V') = gap (U.boxPlus V) (U.boxPlus (V ⊓ V')) := by
    rw [gap_boxPlus_right, gap_boxPlus_right, gap, gap, ← inf_assoc, inf_idem]
  rw [gap, gap, inf_eq_right.mpr hu, sub_right_inj] at hg
  exact hg.le

variable {ι : Type*} (s : Finset ι)

theorem finset_inf_boxPlus (f : ι → Sb X) :
    (s.inf f).boxPlus V = s.inf (fun i => (f i).boxPlus V) := by
  classical
  induction s using Finset.induction_on <;> simp_all [inf_boxPlus]

theorem boxPlus_finset_inf (f : ι → Sb Y) :
    U.boxPlus (s.inf f) = s.inf (fun i => U.boxPlus (f i)) := by
  classical
  induction s using Finset.induction_on <;> simp_all [boxPlus_inf]

end OAI.NumberTheory.Langlands.Sb

namespace OAI.NumberTheory.Langlands

namespace Sb

open Combinatorics.Langlands

/-! Cell calculus. A family of constraints `U i ⊞ V i`. Think of cell i
as an exit to Y modulo V i, on which U i is imposed. -/

open scoped Ac

variable {C : Ac} [Abel C] [Tensor C] [Measured C] [TensorMeasured C] {X Y : C}
  {ι : Type*} (s : Finset ι) (U : ι → Sb X) (V : ι → Sb Y)

theorem cells_upper {Z : Sb (X ⊗ₒ Y)} (h : ∀ i ∈ s, Z ≤ (U i).boxPlus (V i)) :
    gap Z ((tLeft X).sub (s.inf V)) ≤ ∑ i ∈ s, rk (U i) * (len C Y - rk (V i)) := by
  rw [← bot_boxPlus, boxPlus_finset_inf]
  apply (gap_finset_inf_right ..).trans
  exact Finset.sum_le_sum fun i hi => by
    rw [bot_boxPlus, ← gap_boxPlus_tLeft_sub]
    exact gap_mono_left (h i hi) _

/-- Cells with additive codimensions: exact rank under simultaneous cell constraints,
with an additional common constraint W. Cells need not be exhaustive. -/
theorem cells_rank (W : Sb X)
    (ha : ∑ i ∈ s, (len C Y - rk (V i)) = len C Y - rk (s.inf V)) :
    rk ((tRight Y).sub W ⊓ s.inf (fun i => (U i).boxPlus (V i))) =
      rk W * rk (s.inf V) + ∑ i ∈ s, rk (W ⊓ U i) * (len C Y - rk (V i)) := by
  let L := (tRight Y).sub W
  let M := s.inf (fun i => (U i).boxPlus (V i))
  let N := (tLeft X).sub (s.inf V)
  change rk (L ⊓ M) = _
  apply le_antisymm
  · have hu : gap (L ⊓ M) N ≤ _ := cells_upper s (fun i => W ⊓ U i) V fun i hi => by
      rw [inf_boxPlus]
      exact inf_le_inf le_sup_left (Finset.inf_le hi)
    have hn : rk ((L ⊓ M) ⊓ N) ≤ rk W * rk (s.inf V) := by
      rw [← rk_tensor, tensor_eq_inf]
      exact rk_mono (inf_le_inf inf_le_left le_rfl)
    rw [gap, sub_le_iff_le_add'] at hu
    exact hu.trans (add_le_add hn le_rfl)
  · have hl : gap L M ≤ ∑ i ∈ s, gap W (U i) * (len C Y - rk (V i)) := by
      simp_rw [← gap_tRight_sub_boxPlus]
      exact gap_finset_inf_right ..
    simp_rw [gap] at hl
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ha] at hl
    have : rk L = rk W * len C Y := rk_tRight_sub W
    linarith

end Sb
end OAI.NumberTheory.Langlands
