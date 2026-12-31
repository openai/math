module

public import OAI.NumberTheory.Langlands.GM.Roots
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Opposite root brackets via traces; the obtuse angle criterion.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM
open Matrix

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
local notation "A" => Matrix ι ι ℂ
variable (G : Subgroup (Matrix ι ι ℂ)ˣ)

variable {G}
variable {α β : Weight G} {X Y : Matrix ι ι ℂ}


omit [DecidableEq ι] in
lemma trace_BR (X Y Z : A) :
    ((X*Y-Y*X)*Z).trace = (X*(Y*Z-Z*Y)).trace := by
  simp only [sub_mul, mul_sub, mul_assoc, trace_sub]
  rw [← mul_assoc X Z Y, trace_mul_comm _ Y]

omit [DecidableEq ι] in
lemma trace_BL (X Y Z : A) :
    ((X*Y-Y*X)*Z).trace = ((Z*X-X*Z)*Y).trace := by
  rw [trace_mul_comm _ Z, ←trace_BR]

open scoped ComplexOrder

omit [DecidableEq ι] in
lemma trace_nn (X : A) : 0 ≤ (X * Xᴴ).trace :=
  (posSemidef_self_mul_conjTranspose X).trace_nonneg

omit [DecidableEq ι] in
lemma trace_pos (hx : X ≠ 0) : 0 < (X * Xᴴ).trace :=
  lt_of_le_of_ne (trace_nn X)
    (Ne.symm (mt trace_mul_conjTranspose_self_eq_zero_iff.mp hx))

lemma Ray.bracket_opposite (h : Diadem G) (hx : Ray α X) (hy : Ray (-α) Y) :
    X*Y-Y*X = (X*Y).trace • dHt (htOf α) := by
  have hr := hx.bracket h hy
  rw [add_neg_cancel] at hr
  conv => lhs; rw [← h.cut.dHt_diag hr.tan (hr.diag h)]
  rw [← map_smul]
  congr 1
  ext w
  calc
    _ = ((X*Y-Y*X) * dHt (htOf w)).trace := by
      rw [dHt_of]
      change ∑ i, w.val i • (X * Y - Y * X).diag i = _
      simp [trace, Rat.smul_def, mul_comm]
    _ = _ := by
      rw [trace_BL, Shift.iff_dHt.mp hx.shift, smul_mul_assoc, trace_smul,
        AddMonoidHom.smul_apply, htOf_apply, htOf_apply, wdot_comm]
      exact mul_comm ..

lemma Root.obtuse (h : Diadem G) (ha : Root α) (hb : Root β)
    (hne : α ≠ β) (hn : ¬ Root (α-β)) : wdot α β ≤ 0 := by
  obtain ⟨X,hx,hx0⟩ := ha.vector
  obtain ⟨Y,hy,hy0⟩ := hb.vector
  have hc : Commute Yᴴ X := by
    apply Commute.symm
    apply hx.commute h (hy.adj h) <;> rw [← sub_eq_add_neg]
    · exact sub_ne_zero.mpr hne
    · exact hn
  let Z := X*Y-Y*X
  have hh : Yᴴ*Z - Z*Yᴴ =
      ((Y*Yᴴ).trace * (wdot α β : ℂ)) • X := by
    calc
      _ = (Y*Yᴴ-Yᴴ*Y)*X - X*(Y*Yᴴ-Yᴴ*Y) := by
        dsimp [Z]
        simp only [mul_sub, sub_mul, mul_assoc, hc.eq, hc.left_comm]
        abel
      _ = _ := by
        rw [hy.bracket_opposite h (hy.adj h), smul_mul_assoc, mul_smul_comm, ← smul_sub,
          Shift.iff_dHt.mp hx.shift, smul_smul, htOf_apply, wdot_comm]
  have hz : Zᴴ = -(Xᴴ * Yᴴ - Yᴴ * Xᴴ) := by simp [Z]
  have := trace_nn Z
  rw [hz, mul_neg, trace_neg, trace_mul_comm, trace_BR,
    hh, trace_mul_comm, smul_mul_assoc, trace_smul, smul_eq_mul, neg_nonneg] at this
  by_contra! hp
  exact this.not_gt (mul_pos (mul_pos (trace_pos hy0) (by
    rw [← Complex.ofReal_ratCast, Complex.zero_lt_real]; exact_mod_cast hp)) (trace_pos hx0))
