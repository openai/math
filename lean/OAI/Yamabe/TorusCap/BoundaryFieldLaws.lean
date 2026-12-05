module
public import OAI.Yamabe.TorusCap.BoundaryFieldOps
import OAI.Yamabe.Monopole.SpinorBracket
import OAI.Yamabe.Monopole.GaugeBracket

namespace OAI

/-! Fiber algebra: symbol Clifford identities, skew adjoints,
commutation with gauge. -/

public noncomputable section
namespace Yamabe.TorusCap.TangentialFiber
open Yamabe Monopole Manifolds
open scoped RealInnerProductSpace

theorem inner_sym (i w v) :
    ⟪sym i w, v⟫ = -⟪w, sym i v⟫ := by
  simp only [sym_apply, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    inner_vec_left, inner_vec_right, inner_spin_left, inner_spin_right, Spinor.inner_cliff,
    Spinor.cliff'_succ]
  abel

private theorem a_sym_sym (i j k) (w : TangentialFiber) :
    (sym i (sym j w)).connection k = (if k = j then w.connection i else 0) -
      (if i = j then w.connection k else 0) := by
  obtain ⟨j,rfl⟩ : ∃ j', j = i+j' := ⟨j-i, by abel⟩
  obtain ⟨k,rfl⟩ : ∃ k', k = i+k' := ⟨k-i, by abel⟩
  simp only [a_sym, Pi.sub_apply, Pi.single_apply, add_assoc, add_right_inj, left_eq_add]
  fin_cases j <;> fin_cases k <;> simp +decide

theorem sym_anticomm (i j w) :
    sym i (sym j w) + sym j (sym i w) =
      vec i (w.connection j) + vec j (w.connection i) - (if i = j then w+w else 0) := by
  apply ext
  · intro k
    simp only [a_add, a_sub, a_vec, Pi.sub_apply, Pi.add_apply, a_sym_sym, Pi.single_apply,
      eq_comm (a := j) (b := i)]
    by_cases h : i = j
    · subst j; simp only [ite_true, a_add, Pi.add_apply]; abel
    · simp only [ite_eq_right h, a_zero, Pi.zero_apply]; abel
  · have h := Spinor.cliff'_cliff_add (E4.basis i.succ) (E4.basis j.succ) w.spinor
    simp only [Spinor.cliff'_succ] at h
    simp only [v_add, v_sym, h, v_sub, v_vec]
    by_cases hij : i = j
    · simp [hij, two_smul]
    · simp [hij]

theorem a_sym_anticomm (i j w) :
    (sym i w).connection j + (sym j w).connection i = 0 := by
  obtain ⟨j,rfl⟩ : ∃ j', j = i+j' := ⟨j-i, by abel⟩
  simp only [a_sym, Pi.sub_apply, Pi.single_apply, add_assoc, add_right_inj, left_eq_add]
  fin_cases j <;> simp +decide

theorem sym_vec_anticomm (i j b) :
    sym i (vec j b) + sym j (vec i b) = 0 := by
  apply ext_inner_right ℝ
  intro w
  rw [inner_add_left, inner_sym, inner_sym, inner_vec_left, inner_vec_left, ← neg_add,
    ← inner_add_right, a_sym_anticomm, inner_zero_right, neg_zero, inner_zero_left]

theorem diag_sym (A : GaugeAlgebra →L[ℝ] GaugeAlgebra) (V : Spinor →L[ℝ] Spinor) (i : Fin 3)
    (hV : ∀ v, V (Spinor.cliff (E4.basis i.succ) v) =
      Spinor.cliff (E4.basis i.succ) (V v))
    (w) : diag A V (sym i w) = sym i (diag A V w) := by
  apply ext
  · intro j
    simp [a_sym, Pi.single_apply, apply_ite A]
  · simp [hV]

theorem sym_adjoint (i b w) :
    sym i (adjoint b w) = adjoint b (sym i w) := by
  rw [adjoint_diag]
  exact (diag_sym _ _ _ (by simp [Spinor.cliff_apply, Spinor.act_scalar]) _).symm

theorem adjoint_vec (b i c) :
    adjoint b (vec i c) = vec i (GaugeAlgebra.bracket b c) := by
  apply ext
  · intro j
    by_cases h : j = i <;> simp [h]
  · simp

theorem inner_adjoint (b w v) : ⟪adjoint b w, v⟫ = -⟪w, adjoint b v⟫ := by
  simp only [inner_eq, a_adjoint, v_adjoint, GaugeAlgebra.inner_bracket, Spinor.real_inner_act, neg_add, Finset.sum_neg_distrib]

theorem adjoint_bracket (b c w) :
    adjoint (GaugeAlgebra.bracket b c) w = adjoint b (adjoint c w) - adjoint c (adjoint b w) := by
  apply ext
  · intro i
    simp only [a_adjoint, a_sub, Pi.sub_apply]
    exact GaugeAlgebra.bracket_bracket _ _ _
  · simp [Spinor.act_bracket]

theorem bracket_center (t i r j) :
    GaugeAlgebra.bracket ((flatReference t).connection i) ((flatReference r).connection j) = 0 := by
  have h : GaugeAlgebra.bracket (TorusAngles.lie t) (TorusAngles.lie r) = 0 := by
    apply GaugeAlgebra.ext_pr
    · intro k
      simp
      exact .inr (.inr (Lie.ad_self Sp1 ImaginaryQuaternion.Z))
    · simp
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj, h]

theorem adjoint_center_comm (t i r j w) :
    adjoint ((flatReference t).connection i) (adjoint ((flatReference r).connection j) w) =
      adjoint ((flatReference r).connection j) (adjoint ((flatReference t).connection i) w) := by
  rw [← sub_eq_zero, ← adjoint_bracket, bracket_center, map_zero]
  rfl

end Yamabe.TorusCap.TangentialFiber

end

end OAI
