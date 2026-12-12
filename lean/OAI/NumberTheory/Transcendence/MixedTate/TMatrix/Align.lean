module

public import OAI.NumberTheory.Transcendence.MixedTate.TMatrix.Sys
import OAI.NumberTheory.Transcendence.Groups.Affine.Twist

/-!
# Alignment criterion for mixed Hodge comparison

Assuming the expected degrees of basis vectors *as inclusions* for weight and Hodge
filtrations, the system attached to a Tate triangular comparison matrix has the right
Deligne splitting. Applies just as well given one-sided inclusions on the dual, as in
iterated integrals from differential forms on punctured lines.
-/

@[expose] public section
noncomputable section

open Matrix

namespace OAI.NumberTheory.Transcendence.MixedTate

open Groups

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

namespace TMatrix

variable (p : TMatrix n)

def dual : TMatrix n where
  deg i := -p.deg i
  P := glDual p.P
  triangular := by
    intro i j hij
    rw [glDual_val, transpose_apply, p.triangular_inv j i (neg_le_neg_iff.mp hij)]
    rcases eq_or_ne i j with rfl|hne
    · rw [_root_.inv_zpow, _root_.zpow_neg]
    · rw [ite_eq_right hne.symm, ite_eq_right hne]

lemma dual_deg (i : n) : p.dual.deg i = -p.deg i := rfl

lemma dual_P : p.dual.P = glDual p.P := rfl

lemma grade_dual (x : ℂˣ) : gradeUnit p.dual.deg x = glDual (gradeUnit p.deg x) := by
  apply Units.ext
  rw [glDual_val, ← map_inv, gradeUnit_val, gradeUnit_val, diagonal_transpose]
  simp [dual_deg]

lemma dual_toSys : p.dual.toSys = p.toSys.dual := by
  refine RSys.ext rfl ?_
  ext1 t
  rw [toSys_T, grade_dual, dual_P, ← map_inv, ← map_mul, ← map_mul]
  rfl

/-- Pullback of a standard basis vector along comparison. -/
def vec (i : n) : n → ℂ := (p.P⁻¹).val.col i

lemma vec_mem (i : n) (S : Submodule ℂ (n → ℂ))
    (h : (Pi.single i 1 : n → ℂ) ∈ S.map p.P.val.mulVecLin) : p.vec i ∈ S := by
  obtain ⟨v,hv,he⟩ := h
  change p.P.val *ᵥ v = _ at he
  rw [vec, ← mulVec_single_one, ← he, mulVec_mulVec, Units.inv_mul, one_mulVec]
  exact hv

lemma vec_mem_of_star (i : n) (S : Submodule ℂ (n → ℂ))
    (h : ∀ j, p.deg i ≤ p.deg j → star (p.vec j) ∈ S) :
    p.vec i ∈ S := by
  let σ := starRingEnd ℂ
  let A := p.P.val.map σ * (p.P⁻¹).val
  have he : (p.P⁻¹).val.map σ * A = (p.P⁻¹).val := by
    unfold A
    rw [← mul_assoc, ← Matrix.map_mul, Units.inv_mul,
      Matrix.map_one, one_mul] <;> simp
  have hi : p.vec i = ∑ j, A j i • star (p.vec j) := by
    ext k
    calc
      _ = ((p.P⁻¹).val.map σ * A) k i := by rw [he]; rfl
      _ = _ := by
        rw [mul_apply, Finset.sum_apply]
        exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  have ha : ShiftGE p.deg p.deg 0 A :=
    (p.triangular.map σ).ge.mul_zero p.triangular_inv.ge
  rw [hi]
  apply S.sum_mem
  intro j _
  rcases le_or_gt (p.deg i) (p.deg j) with hle|hgt
  · exact S.smul_mem _ (h _ hle)
  · rw [ha (sub_neg.mpr hgt), zero_smul]
    exact S.zero_mem

lemma vec_mem_piece (M : MHS n)
    (hw : ∀ i, p.vec i ∈ M.W (-2 * p.deg i))
    (hf : ∀ i, p.vec i ∈ M.F (-p.deg i)) (i : n) :
    p.vec i ∈ M.piece (-p.deg i, -p.deg i) := by
  rw [MHS.piece, delignePiece]
  dsimp
  rw [show -p.deg i + -p.deg i = -2 * p.deg i by omega]
  refine ⟨⟨hw i,hf i⟩, vec_mem_of_star p i _ (fun j hij => ?_)⟩
  have w : star (p.vec j) ∈ M.W (-2 * p.deg j) :=
    (M.defined_W _).twist_mem_iff (Fixes.rat Complex.conjAe.toRingEquiv) |>.mpr (hw j)
  have f : star (p.vec j) ∈ conjSub (M.F (-p.deg j)) := by
    rw [mem_conjSub, star_star]; exact hf j
  rcases hij.eq_or_lt with hij|hij
  · rw [hij]
    exact Submodule.mem_sup_left ⟨w,f⟩
  · apply Submodule.mem_sup_right
    exact Submodule.mem_iSup_of_mem (-2 * p.deg j)
      (Submodule.mem_iSup_of_mem (show -2 * p.deg j ≤ -2 * p.deg i by omega)
        ⟨w, M.opposed.antiG (by omega) f⟩)

/-- Alignment assuming Deligne pieces contained in the respective character spaces. -/
lemma align (X : HSys n) (M : MHS n)
    (hT : ∀ a, M.piece a ≤ X.hodgePiece id a)
    (hP : X.P = p.P)
    (hw : ∀ i, Pi.single i 1 ∈ X.dRSub (M.W (-2 * p.deg i)))
    (hf : ∀ i, Pi.single i 1 ∈ X.dRSub (M.F (-p.deg i))) :
    X = p.toSys := by
  have hv (i) : p.vec i ∈ X.hodgePiece id (-p.deg i, -p.deg i) :=
    hT _ (p.vec_mem_piece M
      (fun j => p.vec_mem _ _ (by rw [← hP]; exact hw j))
      (fun j => p.vec_mem _ _ (by rw [← hP]; exact hf j)) i)
  refine RSys.ext hP ?_
  ext1 t
  rw [toSys_T, ← mul_inv_eq_iff_eq_mul]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, gradeUnit_val]
  ext i j
  have e := congrFun (RSys.mem_hodgePiece.mp (hv j) t) i
  rw [mul_diagonal, mul_comm]
  rw [hodgeChar_apply] at e
  rw [Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val, _root_.inv_zpow,
    ← _root_.zpow_neg, Units.val_mul, mul_zpow]
  exact e

/-- Dual alignment. -/
lemma align_dual (X : HSys n) (M : MHS n)
    (hT : ∀ a, M.piece a ≤ X.hodgePiece id a)
    (hP : X.dual.P = p.P)
    (hw : ∀ i, Pi.single i 1 ∈ X.dRSub (M.W (2 * p.deg i)))
    (hf : ∀ i, Pi.single i 1 ∈ X.dRSub (M.F (p.deg i))) :
    X.dual = p.toSys := by
  have h : X = p.dual.toSys := by
    apply align _ _ M hT
    · rw [dual_P, ← hP]
      rfl
    · simpa only [dual_deg, neg_mul_neg]
    · simpa only [dual_deg, neg_neg]
  rw [h, dual_toSys]
  rfl

end TMatrix

end OAI.NumberTheory.Transcendence.MixedTate
