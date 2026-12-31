module

public import OAI.NumberTheory.Langlands.LatticeModifications.MosaicNormal
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.NormalLaws
import OAI.Algebra.Langlands.Scale

/-! # The normal polynomial with rational coefficients -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mosaic

open Algebra.Langlands
open MvPolynomial

variable {n : ℕ} {E : Type} {w : List (Step n E)} (a : Mosaic w)

/-- Variable none stands for d. -/
def nPoly : MvPolynomial (Option (Fin w.length)) ℚ :=
  a.normal (X ∘ some) (X none)

lemma aeval_nPoly {A : Type*} [CommRing A] [Algebra ℚ A]
    (f : Option (Fin w.length) → A) :
    aeval f a.nPoly = a.normal (f ∘ some) (f none) := by
  unfold nPoly
  rw [← AlgHom.coe_toRingHom, map_normal]
  simp [Function.comp_def]

section
variable {σ : Type*} (x : Fin w.length → MvPolynomial σ ℚ)
    (h : ∀ i, (x i).IsHomogeneous 1)
    (d : MvPolynomial σ ℚ) (hd : d.IsHomogeneous 1)

include h

private lemma scale_x (t : ℚ) :
    ⇑(aeval (fun i => C t * X i)) ∘ x = (C t : MvPolynomial σ ℚ) • x := by
  funext i
  simpa using aeval_scale_of_homogeneous t (h i)

lemma homogeneous_c (j : ℕ) : (a.c x j).IsHomogeneous j := by
  apply homogeneous_of_scale (pow_right_strictMono₀ (show 1 < (2 : ℚ) by decide)).injective
  rw [← AlgHom.coe_toRingHom, map_c, AlgHom.coe_toRingHom, scale_x x h, c_smul]

include hd

lemma homogeneous_normal : (a.normal x d).IsHomogeneous a.dim := by
  apply homogeneous_of_scale (pow_right_strictMono₀ (show 1 < (2 : ℚ) by decide)).injective
  rw [← AlgHom.coe_toRingHom, map_normal, AlgHom.coe_toRingHom, scale_x x h,
    aeval_scale_of_homogeneous _ hd, pow_one, normal_smul]

lemma homogeneous_defect : (a.defect x d).IsHomogeneous (a.dim - 1) := by
  apply homogeneous_of_scale (pow_right_strictMono₀ (show 1 < (2 : ℚ) by decide)).injective
  rw [← AlgHom.coe_toRingHom, map_defect, AlgHom.coe_toRingHom, scale_x x h,
    aeval_scale_of_homogeneous _ hd, pow_one, defect_smul]

end

lemma homogeneous_nPoly : a.nPoly.IsHomogeneous a.dim :=
  a.homogeneous_normal _ (fun _ => isHomogeneous_X ..) _ (isHomogeneous_X ..)

end OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
