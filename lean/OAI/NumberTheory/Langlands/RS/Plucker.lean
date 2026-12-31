module

public import OAI.NumberTheory.Langlands.ParabolicMap
public import OAI.GroupTheory.Langlands.LeftActionCosets
import Mathlib.LinearAlgebra.Multilinear.Basis

/-!
# Plücker minors for a binary lower flag
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.RS

open GroupTheory.Langlands

open Matrix Function

/-- Relations between full-row-size minors persist upon postmultiplication. -/
private lemma det_mul_ext {m n R : Type} [Fintype m] [DecidableEq m] [Fintype n] [CommRing R]
    (A B : Matrix m n R) (c : R)
    (h : ∀ j : m → n, (A.submatrix id j).det = c * (B.submatrix id j).det)
    (X : Matrix n m R) :
    (A * X).det = c * (B * X).det := by
  classical
  let ml (D : Matrix m n R) : MultilinearMap R (fun _ : m => n → R) R :=
    detRowAlternating.toMultilinearMap.compLinearMap fun _ => D.mulVecLin
  have hx (D) : ml D X.col = (D * X).det :=
    (D * X).det_transpose
  have hb (D) (j : m → n) :
      ml D (fun i => Pi.basisFun R n (j i)) = (D.submatrix id j).det := by
    rw [← det_transpose]
    change (Matrix.of (fun i => D *ᵥ Pi.basisFun R n (j i))).det = _
    congr 1
    ext i k
    simp [Pi.basisFun_apply, mulVec_single]
  have hh : ml A = c • ml B := by
    apply Module.Basis.ext_multilinear (fun _ => Pi.basisFun R n)
    intro j
    rw [_root_.smul_apply, smul_eq_mul, hb, hb, h]
  rw [← hx, hh, _root_.smul_apply, smul_eq_mul, hx]

variable {n : ℕ} {R : Type} [CommRing R] (s : Blocks n Bool)

/-- Top-block Plücker coordinates, redundantly allowing arbitrary ordered columns. -/
def plucker (g : MGL n R) (j : Fin (s.size false) → Fin n) : R :=
  (g.val.submatrix (s.coord false) j).det

lemma lower_iff_entries (g : MGL n R) :
    g ∈ s.lower R ↔ ∀ i j, g.val (s.coord false i) (s.coord true j) = 0 := by
  rw [s.mem_lower_iff_transpose, s.mem_parabolic]
  constructor
  · intro h i j
    change g.transpose.val (s.coord true j) (s.coord false i) = 0
    exact h (by rw [s.idx_coord, s.idx_coord]; decide)
  · intro h i j hij
    obtain ⟨b,k,rfl⟩ := s.exists_coord i
    obtain ⟨a,l,rfl⟩ := s.exists_coord j
    rw [s.idx_coord, s.idx_coord] at hij
    cases a <;> cases b <;> try contradiction
    exact h l k

lemma plucker_lower_mul (p : s.lower R) (g : MGL n R) (j) :
    plucker s (p.1 * g) j = (MGL.det (s.lowerProj p false) : R) * plucker s g j := by
  have htop : (p.1 * g).val.submatrix (s.coord false) j =
      (s.lowerProj p false).val * g.val.submatrix (s.coord false) j := by
    ext x y
    rw [Units.val_mul, submatrix_apply, mul_apply, s.sum_coord, Fintype.sum_bool]
    simp only [(lower_iff_entries s _).mp p.2 x, zero_mul, Finset.sum_const_zero, zero_add,
      mul_apply, s.lowerProj_apply, submatrix_apply]
  rw [plucker, htop, det_mul]
  rfl

lemma plucker_map {S : Type} [CommRing S] (f : R →+* S) (g : MGL n R) (j) :
    plucker s (MGL.map f g) j = f (plucker s g j) :=
  (f.map_det _).symm

private lemma top_inv (g : MGL n R) :
    g.val.submatrix (s.coord false) id * (g⁻¹).val.submatrix id (s.coord false) = 1 := by
  change ((g * g⁻¹).val.submatrix (s.coord false) (s.coord false)) = 1
  rw [mul_inv_cancel]
  ext x y
  simp [one_apply, s.coord_inj]

lemma exists_plucker_ne_zero [Nontrivial R] (g : MGL n R) :
    ∃ j, plucker s g j ≠ 0 := by
  by_contra! h
  let A := g.val.submatrix (s.coord false) id
  have hd := det_mul_ext A A 0 (fun j => by rw [zero_mul]; exact h j)
    ((g⁻¹).val.submatrix id (s.coord false))
  rw [top_inv, det_one, zero_mul] at hd
  exact one_ne_zero hd

lemma flag_eq_of_plucker (g h : MGL n R) (c : R) (hp : ∀ j, plucker s g j = c * plucker s h j) :
    leftMk (s.lower R) g = leftMk (s.lower R) h := by
  rw [leftMk_eq, lower_iff_entries]
  intro i j
  let A := g.val.submatrix (s.coord false) id
  let B := h.val.submatrix (s.coord false) id
  let X := (g⁻¹).val.submatrix id (s.coord false)
  let v := (h⁻¹).val.col (s.coord true j)
  have hd := det_mul_ext A B c hp (X.updateCol i v)
  rw [mul_updateCol, mul_updateCol, top_inv] at hd
  have dz : ((B * X).updateCol i (B *ᵥ v)).det = 0 := by
    refine det_eq_zero_of_column_eq_zero i fun x => ?_
    rw [updateCol_self]
    change (h * h⁻¹).val (s.coord false x) (s.coord true j) = 0
    rw [mul_inv_cancel, Units.val_one, one_apply, ite_eq_right (s.coord_ne_of_ne (by decide) x j)]
  have da : (updateCol 1 i (A *ᵥ v)).det = (A *ᵥ v) i := by
    simpa [one_apply] using det_updateCol_sum 1 i (A *ᵥ v)
  rw [da, dz, mul_zero] at hd
  exact hd

variable {K : Type} [Field K]

/-- Choose a non-vanishing Plücker coordinate. -/
def pivot (g : MGL n K) :=
  (exists_plucker_ne_zero s g).choose

def pivotVal (g : MGL n K) : Kˣ :=
  Units.mk0 (plucker s g (pivot s g)) (exists_plucker_ne_zero s g).choose_spec

/-- Affine coordinates in the chart at some non-vanishing Plücker coordinate. -/
def flagCoords (g : MGL n K) (j : Fin (s.size false) → Fin n) : K :=
  ((pivotVal s g : K)⁻¹) * plucker s g j

lemma flagCoords_pivot (g : MGL n K) :
    flagCoords s g (pivot s g) = 1 :=
  inv_mul_cancel₀ (pivotVal s g).ne_zero

lemma flagCoords_injective :
    Injective (fun x : MGL n K ⧸ s.lower K => flagCoords s (leftOut x)) := by
  intro x y he
  let g := leftOut x
  let h := leftOut y
  change flagCoords s g = flagCoords s h at he
  suffices leftMk (s.lower K) g = leftMk (s.lower K) h by simpa [g,h] using this
  refine flag_eq_of_plucker s g h ((pivotVal s g : K) * (pivotVal s h : K)⁻¹) fun j => ?_
  have hj := congrFun he j
  unfold flagCoords at hj
  rw [mul_assoc, ← hj, mul_inv_cancel_left₀ (pivotVal s g).ne_zero]

end OAI.NumberTheory.Langlands.RS
