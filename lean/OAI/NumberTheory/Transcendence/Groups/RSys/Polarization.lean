module

public import OAI.NumberTheory.Transcendence.Groups.RSys.WeightDefs
public import OAI.NumberTheory.Transcendence.Groups.RSys.Hom
import OAI.NumberTheory.Transcendence.Groups.RSys.Sub
import OAI.NumberTheory.Transcendence.Groups.RSys.Tate
import OAI.NumberTheory.Transcendence.Groups.RSys.Reindex
import Mathlib.Analysis.Matrix.Order

/-!
# Polarizations

Polarizations (`WeightDefs`) pass to subquotients, direct sums, tensors
and duals. The splitting and projector statements are proved directly
here by positivity, without using reductivity.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix Function
open scoped ComplexOrder Kronecker

variable {K L : IntermediateField ℚ ℂ} {I J : Type*}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

omit [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m] in
lemma IsRationalPoint.conjTranspose_eq {f : Matrix n m ℂ} (h : IsRationalPoint ℚ f) :
    fᴴ = fᵀ :=
  congrArg Matrix.transpose (h (σ := Complex.conjAe.toRingEquiv) (Fixes.rat _))

lemma posDef_fromBlocks {A : Matrix n n ℂ} {D : Matrix m m ℂ}
    (hA : A.PosDef) (hD : D.PosDef) :
    (fromBlocks A 0 0 D).PosDef := by
  have hs : (fromBlocks A 0 0 D).PosSemidef := by
    let := hA.isUnit.invertible
    simpa only [conjTranspose_zero] using
      (hA.fromBlocks₁₁ (0 : Matrix n m ℂ) D).mpr (by simpa using hD.posSemidef)
  apply hs.posDef_iff_isUnit.mpr
  rw [isUnit_iff_isUnit_det, det_fromBlocks_zero₂₁]
  exact ((isUnit_iff_isUnit_det A).mp hA.isUnit).mul ((isUnit_iff_isUnit_det D).mp hD.isUnit)

namespace RSys

variable {X : RSys K I n} {Y : RSys K I m}
variable {i : I} {t t' : RSys K I Unit} {B : Matrix n n ℂ} {D : Matrix m m ℂ}

namespace IsPolarization

lemma restrict (hKL : K ≤ L) {r : J → I} {j : J} (h : X.IsPolarization (r j) t B) :
    (X.restrict L r).IsPolarization j (t.restrict L r) B :=
  ⟨h.isHom.restrict hKL r, h.posDef⟩

lemma sum (h : X.IsPolarization i t B) (h' : Y.IsPolarization i t D) :
    (X.sum Y).IsPolarization i t (fromBlocks B 0 0 D) where
  isHom := by
    rw [dual_sum, ← sum_lineTwist]
    exact h.isHom.sum h'.isHom
  posDef := by
    rw [sum_T, glSum_val, fromBlocks_multiply]
    simpa using posDef_fromBlocks h.posDef h'.posDef

lemma tens (h : X.IsPolarization i t B) (h' : Y.IsPolarization i t' D) :
    (X.tens Y).IsPolarization i (t.lineTwist t') (B ⊗ₖ D) where
  isHom := by
    rw [dual_tens, ← tens_lineTwist]
    exact h.isHom.tens h'.isHom
  posDef := by
    rw [tens_T, glTens_val, ← mul_kronecker_mul]
    exact h.posDef.kronecker h'.posDef

lemma dual (h : X.IsPolarization i t B) :
    X.dual.IsPolarization i t.dual (B⁻¹)ᵀ where
  isHom := by
    obtain ⟨U, rfl⟩ := h.isUnit
    simpa [dual_lineTwist] using h.isHom.inv.dual
  posDef := by
    rw [dual_T, glDual_val, coe_units_inv, ← transpose_mul, ← Matrix.mul_inv_rev]
    exact h.posDef.inv.transpose

lemma pullback (h : Y.IsPolarization i t D) {f} (hf : X.IsHom Y f)
    (hi : Injective f.mulVec) :
    X.IsPolarization i t (fᵀ * D * f) where
  isHom := ((hf.dual.lineTwist t).comp h.isHom).comp hf
  posDef := by
    rw [Matrix.mul_assoc, hf.comm, ← Matrix.mul_assoc, Matrix.mul_assoc fᵀ,
      ← hf.rat.conjTranspose_eq]
    exact h.posDef.conjTranspose_mul_mul_same hi

lemma lineTwist (h : X.IsPolarization i t B) (h' : t'.T i = 1) :
    (X.lineTwist t').IsPolarization i (t.lineTwist (t'.lineTwist t')) B where
  isHom := by
    have ht : t'.dual.lineTwist t' = unit K I := by
      rw [lineTwist_comm, lineTwist_dual_self]
    rw [dual_lineTwist, lineTwist_assoc, @lineTwist_comm _ _ t (t'.lineTwist t'),
      ← lineTwist_assoc t'.dual, ← lineTwist_assoc t'.dual, ht, unit_lineTwist,
      lineTwist_comm t' t, ← lineTwist_assoc]
    exact h.isHom.lineTwist t'
  posDef := by simpa [h'] using h.posDef

end IsPolarization

variable (K i) in
lemma unit_polarizable : (unit K I).Polarizable i (unit K I) :=
  ⟨1, by rw [dual_unit, unit_lineTwist]; exact (unit K I).isHom_id,
     by simpa using (PosDef.one (n := Unit) (R := ℂ))⟩

variable (X i t) in
lemma polarizable_of_isEmpty [IsEmpty n] : X.Polarizable i t := by
  refine ⟨0, X.isHom_zero _, ?_⟩
  rw [Subsingleton.elim ((0 : Matrix n n ℂ) * (X.T i).val) 1]
  exact PosDef.one

namespace Polarizable

lemma restrict (hKL : K ≤ L) {r : J → I} {j : J} (h : X.Polarizable (r j) t) :
    (X.restrict L r).Polarizable j (t.restrict L r) := by
  obtain ⟨_, h⟩ := h
  exact ⟨_, h.restrict hKL⟩

lemma sum (h : X.Polarizable i t) (h' : Y.Polarizable i t) :
    (X.sum Y).Polarizable i t := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, h'⟩ := h'
  exact ⟨_, h.sum h'⟩

lemma tens (h : X.Polarizable i t) (h' : Y.Polarizable i t') :
    (X.tens Y).Polarizable i (t.lineTwist t') := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, h'⟩ := h'
  exact ⟨_, h.tens h'⟩

lemma dual (h : X.Polarizable i t) : X.dual.Polarizable i t.dual := by
  obtain ⟨_, h⟩ := h
  exact ⟨_, h.dual⟩

lemma lineTwist (h : X.Polarizable i t) (h' : t'.T i = 1) :
    (X.lineTwist t').Polarizable i (t.lineTwist (t'.lineTwist t')) := by
  obtain ⟨_, h⟩ := h
  exact ⟨_, h.lineTwist h'⟩

lemma tateTwist {w : ℤ} (h : X.Polarizable i (t.linePow (-w))) (ht : t.T i = 1) (a : ℤ) :
    (X.tateTwist t a).Polarizable i (t.linePow (-(w - 2 * a))) := by
  rw [show -(w - 2 * a) = -w + (a + a) by omega, linePow_add, linePow_add]
  exact h.lineTwist (by simp [ht])

lemma of_mono (h : Y.Polarizable i t) {f} (hf : X.IsHom Y f)
    (hi : Injective f.mulVec) : X.Polarizable i t := by
  obtain ⟨_, h⟩ := h
  exact ⟨_, h.pullback hf hi⟩

lemma of_epi (h : X.Polarizable i t) {f} (hf : X.IsHom Y f)
    (hs : Surjective f.mulVec) : Y.Polarizable i t :=
  (h.dual.of_mono hf.dual (minj_transpose.mpr hs)).dual

lemma subquotient (h : Y.Polarizable i t) (hs : X.Subquotient Y) :
    X.Polarizable i t := by
  obtain ⟨_, _, _, _, hf, hi, hg, hs⟩ := hs
  exact (h.of_mono hf hi).of_epi hg hs

lemma reindex (h : X.Polarizable i t) (e : n ≃ m) :
    (X.reindex e).Polarizable i t :=
  h.subquotient (X.reindex_subquotient e)

lemma split_mono (h : Y.Polarizable i t) {f} (hf : X.IsHom Y f)
    (hi : Injective f.mulVec) :
    ∃ g, Y.IsHom X g ∧ g * f = 1 := by
  obtain ⟨_, h⟩ := h
  have hp := h.pullback hf hi
  obtain ⟨_, hg, he, -⟩ := hp.isHom.exists_inverse (mbij_gl hp.isUnit.unit)
  exact ⟨_, hg.comp ((hf.dual.lineTwist t).comp h.isHom), by rw [Matrix.mul_assoc, he]⟩

lemma split_epi (h : X.Polarizable i t) {f} (hf : X.IsHom Y f)
    (hs : Surjective f.mulVec) :
    ∃ g, Y.IsHom X g ∧ f * g = 1 := by
  obtain ⟨g, hg, he⟩ := h.dual.split_mono hf.dual (minj_transpose.mpr hs)
  exact ⟨_, hg.dual, by simpa using congrArg Matrix.transpose he⟩

lemma projector (hp : X.Polarizable i t) {U} (h : X.IsSub U) :
    ∃ f, X.IsHom X f ∧ f * f = f ∧ f.mulVecLin.range = U := by
  obtain ⟨_, _, f, hf, hi, rfl⟩ := h.exists_mono
  obtain ⟨g, hg, he⟩ := hp.split_mono hf hi
  refine ⟨_, hf.comp hg, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc g, he, Matrix.one_mul]
  · exact mat_range_mul_of_surjective (msurj_of_rightInverse he)

lemma subquotient_iff_mono (h : Y.Polarizable i t) :
    X.Subquotient Y ↔ ∃ f, X.IsHom Y f ∧ Injective f.mulVec := by
  constructor
  · rintro ⟨_, _, _, _, hf, hi, hg, hs⟩
    obtain ⟨_, hj, he⟩ := (h.of_mono hf hi).split_epi hg hs
    exact ⟨_, hf.comp hj, minj_mul hi (minj_of_leftInverse he)⟩
  · rintro ⟨_, hf, hi⟩
    exact .of_mono hf hi

lemma subquotient_iff_epi (h : Y.Polarizable i t) :
    X.Subquotient Y ↔ ∃ f, Y.IsHom X f ∧ Surjective f.mulVec := by
  constructor
  · rintro ⟨_, _, _, _, hf, hi, hg, hs⟩
    obtain ⟨_, hj, he⟩ := h.split_mono hf hi
    exact ⟨_, hg.comp hj, msurj_mul hs (msurj_of_rightInverse he)⟩
  · rintro ⟨_, hf, hs⟩
    exact .of_epi hf hs

end Polarizable
end RSys
end OAI.NumberTheory.Transcendence.Groups
