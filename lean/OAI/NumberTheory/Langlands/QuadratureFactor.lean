module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature.Signal
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.LDL
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Targeting markers

Build lower invertible W for which B=R W has gram 2I−H.
-/

@[expose] public section

noncomputable section

open Function Matrix
open scoped BigOperators ComplexConjugate

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature


variable {n : ℕ} {I : Type} [Fintype I]

open scoped ComplexOrder

private theorem spill {x : Column n} (h : xᴴ * x = 1) :
    (1 - x*xᴴ).PosSemidef := by
  have sq : (x*xᴴ)*(x*xᴴ) = x*xᴴ := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc xᴴ,h,Matrix.one_mul]
  have a := posSemidef_self_mul_conjTranspose (1 - x*xᴴ)
  rwa [conjTranspose_sub,conjTranspose_one,conjTranspose_mul,conjTranspose_conjTranspose,
    Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,sq,sub_self,sub_zero] at a

namespace Probe

variable (s : Probe I n) (a : Blend (Fin n))

theorem H_pos : (s.H a).PosSemidef := by
  rw [H_eq]
  exact posSemidef_sum _ (fun i _ =>
    (posSemidef_self_mul_conjTranspose _).smul (s.b.nonneg i))

private theorem complementary : (1 - s.H a).PosSemidef := by
  have p := posSemidef_sum Finset.univ
    (fun i _ => (spill (s.unit a i)).smul (s.b.nonneg i))
  simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,s.b.sum,one_smul] at p
  rwa [H_eq]

def Target (W : Slab n) : Prop :=
  gram (a.R * W) = 1 + 1 - s.H a

end Probe


private theorem diag_root (d : Fin n → ℂ) (nn : ∀ j, 0 ≤ d j) :
    ∃ r : Fin n → ℂ, diagonal r * (diagonal r)ᴴ = diagonal d := by
  refine ⟨fun j => (Real.sqrt (d j).re : ℂ),?_⟩
  rw [diag_herm,diagonal_mul_diagonal]
  congr 1
  funext j
  obtain ⟨h,k⟩ := Complex.nonneg_iff.mp (nn j)
  rw [← Complex.ofReal_mul,Real.mul_self_sqrt h]
  exact Complex.ext rfl k

private theorem chol {A : Slab n} (h : A.PosDef) :
    ∃ B, Lower B ∧ gram B = A := by
  have nn : (LDL.diag h).PosSemidef := by
    rw [LDL.diag_eq_lowerInv_conj]
    exact h.posSemidef.mul_mul_conjTranspose_same _
  obtain ⟨r,root⟩ := diag_root (LDL.diagEntries h) (fun j => by
    have : (0:ℂ) ≤ LDL.diag h j j := nn.diag_nonneg
    rwa [LDL.diag, diagonal_apply_eq] at this)
  change _ = LDL.diag h at root
  refine ⟨LDL.lower h * diagonal r,?_,?_⟩
  · have inv : (LDL.lowerInv h).BlockTriangular OrderDual.toDual :=
      LDL.isLowerTriangular_lowerInv h
    have low : (LDL.lower h).BlockTriangular OrderDual.toDual :=
      blockTriangular_inv_of_blockTriangular inv
    intro j k e
    rw [mul_diagonal,low e,zero_mul]
  rw [gram,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc (LDL.lower h),
    root,LDL.lower_conj_diag]


theorem target_exists (s : Probe I n) (a : Blend (Fin n)) :
    ∃ W, Lower W ∧ IsUnit W ∧ s.Target a W := by
  have h : (1 + 1 - s.H a).PosDef := by
    rw [add_sub_assoc]
    exact PosDef.one.add_posSemidef (s.complementary a)
  obtain ⟨B,low,eq⟩ := chol h
  have bu : IsUnit B :=
    isUnit_of_mul_isUnit_left (show IsUnit (gram B) by rw [eq]; exact h.isUnit)
  let d (j) := (a.root j)⁻¹
  have rwB : a.R * (diagonal d * B) = B := by
    ext j k
    rw [Blend.R,diagonal_mul,diagonal_mul]
    exact mul_inv_cancel_left₀ (a.root_ne _) _
  refine ⟨diagonal d * B,?_,isUnit_of_mul_isUnit_right (rwB.symm ▸ bu),?_⟩
  · intro j k e
    rw [diagonal_mul,low e,mul_zero]
  rw [Probe.Target,rwB,eq]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature
