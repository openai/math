module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature.Test
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.LinearAlgebra.Trace

/-!
# Dimension and projection for tests
-/

@[expose] public section

noncomputable section

open Function Matrix
open scoped BigOperators ComplexConjugate

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature


variable {n : ℕ} {I : Type} [Fintype I]

theorem euclid_mul (A : Slab n) (x : Column n) :
    euclid (A*x) = A.toEuclideanLin (euclid x) := rfl

theorem euclid_inner (x y : Column n) :
    inner ℂ (euclid x) (euclid y) = (xᴴ*y) () () := by
  rw [euclid,euclid,EuclideanSpace.inner_toLp_toLp,dotProduct_comm]
  rfl

theorem euclid_inj : Injective (euclid (n := n)) := by
  intro x y h
  ext i ⟨⟩
  exact congrArg (fun v : Vec n => v i) h

private theorem lin_mul (A B : Slab n) :
    (A*B).toEuclideanLin = A.toEuclideanLin.comp B.toEuclideanLin :=
  toLpLin_mul 2 2 2 _ _

namespace Probe
variable (s : Probe I n)

theorem count : s.t + s.q = n :=
  s.competitors.finrank_add_finrank_orthogonal.trans (by simp [Vec])

theorem rel_of {x : Column n} (h : ∀ i, i ≠ s.target → (s.v i)ᴴ * x = 0) :
    euclid x ∈ s.relations := by
  rw [relations,Submodule.mem_orthogonal]
  intro u hu
  unfold competitors at hu
  induction hu using Submodule.span_induction with
  | mem _ hmem =>
    obtain ⟨⟨i,hi⟩,rfl⟩ := hmem
    rw [euclid_inner,h i hi]
    rfl
  | zero => exact inner_zero_left _
  | add _ _ _ _ ih ih' => rw [inner_add_left,ih,ih',add_zero]
  | smul _ _ _ ih => rw [inner_smul_left,ih,mul_zero]


theorem dim_markers {W : Slab n} (unit : IsUnit W) :
    Module.finrank ℂ (s.markers W) = s.q := by
  have hu : IsUnit Wᴴ := unit.star
  let A := Wᴴ.toEuclideanLin
  let B := toEuclideanLin (↑(hu.unit⁻¹) : Slab n)
  let f : Vec n ≃ₗ[ℂ] Vec n := LinearEquiv.ofLinearMap A B
    (by dsimp [A,B]; rw [← lin_mul,hu.mul_val_inv]; exact toLpLin_one _)
    (by dsimp [A,B]; rw [← lin_mul,hu.val_inv_mul]; exact toLpLin_one _)
  exact f.finrank_map_eq s.relations

private theorem projects (W : Slab n) :
    LinearMap.IsProj (s.markers W) (s.projection W).toEuclideanLin := by
  rw [projection,LinearEquiv.apply_symm_apply]
  exact ⟨fun x => ((s.markers W).orthogonalProjectionOnto x).property,
    fun _ => Submodule.starProjection_eq_self_iff.mpr⟩

/-- Properties for taking limits. -/
structure Valid (W P : Slab n) : Prop where
  herm : Pᴴ = P
  idem : P*P = P
  trace : tr P = s.q
  holds (x : Column n) : euclid x ∈ s.relations → P * (Wᴴ * x) = Wᴴ * x

theorem valid {W} (unit : IsUnit W) : s.Valid W (s.projection W) where
  herm := by
    apply isSymmetric_toEuclideanLin_iff.mp
    rw [projection,LinearEquiv.apply_symm_apply]
    exact Submodule.starProjection_isSymmetric _
  idem := by
    apply toEuclideanLin.injective
    rw [lin_mul]
    exact (s.projects W).isIdempotentElem

  trace := by
    have id := (s.projects W).trace
    rw [s.dim_markers unit,toEuclideanLin_eq_toLin_orthonormal,trace_toLin_eq] at id
    rw [tr,id,Complex.natCast_re]
  holds x hx := by
    apply euclid_inj
    rw [euclid_mul,euclid_mul]
    exact (s.projects W).map_id _ ⟨_,hx,rfl⟩

end Probe

end OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature
