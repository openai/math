module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature.Projection

/-!
# Response matrices and orthogonality
-/

@[expose] public section

noncomputable section

open Function Matrix
open scoped BigOperators ComplexConjugate

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature


variable {n : ℕ} {I : Type} [Fintype I]

theorem diag_herm (d : Fin n → ℝ) :
    (diagonal (fun i => (d i : ℂ)))ᴴ = diagonal (fun i => (d i : ℂ)) := by
  ext i j
  by_cases e : i = j
  · subst j; simp
  · simp [e,Ne.symm e]

namespace Blend

variable (a : Blend (Fin n))

def root (j) := (Real.sqrt (a.w j) : ℂ)
def R : Slab n := diagonal a.root

theorem root_sq (j) : a.root j * a.root j = ↑(a.w j) := by
  rw [root,← Complex.ofReal_mul,Real.mul_self_sqrt (a.pos j).le]

theorem root_ne (j) : a.root j ≠ 0 := by
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (a.pos j)).ne'

theorem R_herm : a.Rᴴ = a.R := diag_herm _

theorem sandwich (A : Slab n) (j) : (a.R * A * a.R) j j = a.w j * A j j := by
  rw [R,mul_diagonal,diagonal_mul,← root_sq]
  ring

end Blend

namespace Probe
variable (s : Probe I n) (a : Blend (Fin n))

theorem v_star (i j) : (s.v i)ᴴ () j = (s.u i : ℂ) ^ s.shift j := by
  rw [conjTranspose_apply,v,of_apply,← Circle.coe_zpow,Complex.star_def,
    ← Circle.coe_inv_eq_conj,zpow_neg,inv_inv,Circle.coe_zpow]


theorem response (j k) :
    s.C j k = ∑ i, (s.b.w i : ℂ) * (s.u i : ℂ) ^ (s.shift k - s.shift j) := by
  rw [C,Matrix.sum_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.smul_apply,Complex.real_smul,Matrix.mul_apply,Fintype.sum_unique]
  change _ * (s.v i j () * (s.v i)ᴴ () k) = _
  rw [v_star,v,of_apply,← Circle.coe_zpow,← Circle.coe_zpow,← Circle.coe_mul,
    ← zpow_add,Circle.coe_zpow]
  rw [add_comm (-s.shift j),sub_eq_add_neg]

theorem diag (j) : s.C j j = 1 := by
  simp only [s.response,sub_self,zpow_zero,mul_one]
  rw [← Complex.ofReal_sum,s.b.sum,Complex.ofReal_one]

def h (i : I) := a.R * s.v i

def H := a.R * s.C * a.R

theorem H_eq : s.H a = ∑ i, s.b.w i • (s.h a i * (s.h a i)ᴴ) := by
  rw [H,C,Matrix.mul_sum,Matrix.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.mul_smul,Matrix.smul_mul,h,conjTranspose_mul,a.R_herm]
  simp only [Matrix.mul_assoc]

theorem test (i k) : ((s.h a i)ᴴ * s.h a k) () () =
    pulse a.w s.shift (s.u i / s.u k) := by
  rw [h,h,conjTranspose_mul,a.R_herm,Matrix.mul_apply,pulse]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Blend.R,mul_diagonal,diagonal_mul,v_star,v,of_apply,Circle.coe_div,
    div_zpow,zpow_neg,div_eq_mul_inv,← a.root_sq]
  ring


theorem unit (i) : (s.h a i)ᴴ * s.h a i = 1 := by
  apply Matrix.ext; rintro ⟨⟩ ⟨⟩
  rw [test,div_self',a.pulse_one,Matrix.one_apply_eq]

variable {s a}

theorem orth (sel : s.Selected a) {i} (hi : i ≠ s.target) :
    (s.h a i)ᴴ * s.h a s.target = 0 := by
  apply Matrix.ext; rintro ⟨⟩ ⟨⟩
  rw [test]
  exact sel _ hi

theorem eig (sel : s.Selected a) :
    s.H a * s.h a s.target = s.b.w s.target • s.h a s.target := by
  rw [H_eq,Matrix.sum_mul,Finset.sum_eq_single s.target]
  · rw [Matrix.smul_mul,Matrix.mul_assoc,unit,Matrix.mul_one]
  · intro i _ hi
    rw [Matrix.smul_mul,Matrix.mul_assoc,orth sel hi,Matrix.mul_zero,smul_zero]
  · simp

theorem target_rel (sel : s.Selected a) :
    euclid (a.R * s.h a s.target) ∈ s.relations := by
  apply rel_of
  intro i hi
  simpa only [h,conjTranspose_mul,a.R_herm,Matrix.mul_assoc] using orth sel hi

end Probe

end OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature
