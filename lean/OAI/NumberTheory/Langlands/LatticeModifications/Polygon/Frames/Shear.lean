module

public import OAI.NumberTheory.Langlands.LatticeModifications.Polygon.Gauss

/-!
# Shear action on open polygon input space

On the principal open where the joint column matrix is invertible,
we can uniquely shear each dual row block to add arbitrary translations
to the Gauss cutters, while keeping all the column blocks unchanged.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Polygon.Frames

open Matrix

variable {n : ℕ} {E R S : Type} [CommRing R] [CommRing S]
  {w : List (Step n E)} {b : Polygon w}
  (k : b.Frames R) (ht : ∑ i, b.wt i = n)

/-- Open test. -/
def det := (k.U.submatrix id (b.colEquiv ht).symm).det

lemma isUnit_det_of_cut (h : k.cut = 0) : IsUnit (k.det ht) := by
  have hUD := (Matrix.mul_eq_one_comm_of_equiv (b.colEquiv ht)).mp (k.DU_of_cut h)
  rw [det, ← Matrix.isUnit_iff_isUnit_det]
  exact (Units.mkOfMulEqOne (k.U.submatrix id (b.colEquiv ht).symm)
    (k.D.submatrix (b.colEquiv ht).symm id)
    (by rw [submatrix_mul_equiv, hUD, submatrix_id_id])).isUnit

variable {k ht}

lemma exists_inv (h : IsUnit (k.det ht)) :
    ∃ W : Matrix b.Columns (Fin n) R, W * k.U = 1 ∧ k.U * W = 1 := by
  let e := b.colEquiv ht
  let M := k.U.submatrix id e.symm
  have hM : M.submatrix id e = k.U := by ext; simp [M]
  have hm : k.U * (M⁻¹.submatrix e id) = 1 := by
    rw [← hM, submatrix_mul_equiv, M.mul_nonsing_inv h, submatrix_id_id]
  exact ⟨_, (Matrix.mul_eq_one_comm_of_equiv e).mpr hm, hm⟩

variable (z : b.Cells → R)

def row (i j : b.Edge) : Matrix (b.Slice i) (b.Slice j) R :=
  .of fun a c => if h : j < i then z ⟨j, ⟨i, h⟩, a, c⟩ else 0

lemma row_self (i : b.Edge) : row z i i = 0 := by ext; simp [row]

lemma row_add (y : b.Cells → R) (i j : b.Edge) :
    row (z + y) i j = row z i j + row y i j := by
  ext
  by_cases h : j < i <;> simp [row, h]

lemma row_zero (i j : b.Edge) :
    row (0 : b.Cells → R) i j = 0 := by ext; simp [row]

variable {z}

/-- Shear law on dual frames. -/
def Shear (k l : b.Frames R) (z : b.Cells → R) : Prop :=
  ∀ i j, ((l i)⁻¹).val * k.u j = ((k i)⁻¹).val * k.u j + b.inc R i * row z i j

lemma shear_refl (k : b.Frames R) : Shear k k 0 := by simp [Shear, row_zero]

variable {l : b.Frames R} (h : Shear k l z)
include h

lemma Shear.u (i : b.Edge) : l.u i = k.u i := by
  have m := h i i
  rw [Frames.u, row_self, Matrix.mul_zero, add_zero, ← Matrix.mul_assoc ((k i)⁻¹).val,
    Units.inv_mul, Matrix.one_mul] at m
  rw [Frames.u, Frames.u]
  conv_lhs => rw [← m]
  rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]

lemma Shear.det (ht : ∑ i, b.wt i = n) : l.det ht = k.det ht := by
  simp only [Frames.det, U, h.u]

lemma Shear.cut : l.cut = k.cut + z := by
  funext ⟨j, ⟨i, hj⟩, a, c⟩
  have hv : l.v i * l.u j = k.v i * k.u j + row z i j := by
    rw [h.u, v, v, Matrix.mul_assoc, h, Matrix.mul_add, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, dir, Matrix.one_mul]
  simp [Frames.cut, hv, row, hj]

lemma Shear.trans {m : b.Frames R} {y : b.Cells → R} (g : Shear l m y) :
    Shear k m (z + y) := by
  intro i j
  rw [← h.u, g, h.u, h, add_assoc, row_add, Matrix.mul_add]

lemma Shear.unique (hk : IsUnit (k.det ht)) {m : b.Frames R} (g : Shear k m z) :
    l = m := by
  obtain ⟨W, _, hw⟩ := exists_inv hk
  funext i
  apply inv_injective
  apply Units.ext
  have eq : ((l i)⁻¹).val * k.U = ((m i)⁻¹).val * k.U := by
    ext r ⟨j, c⟩
    exact congrFun₂ ((h i j).trans (g i j).symm) r c
  rw [← mul_one ((l i)⁻¹).val, ← hw, ← Matrix.mul_assoc, eq, Matrix.mul_assoc, hw, mul_one]

omit h

lemma exists_shear (hk : IsUnit (k.det ht)) (z : b.Cells → R) :
    ∃ l, Shear k l z := by
  obtain ⟨W, hw, _⟩ := exists_inv hk
  suffices ∀ i : b.Edge, ∃ x : (Matrix (Fin n) (Fin n) R)ˣ, ∀ j,
      (x⁻¹).val * k.u j = ((k i)⁻¹).val * k.u j + b.inc R i * row z i j from
    Classical.skolem.mp this
  intro i
  let M : Matrix (b.Slice i) b.Columns R := .of fun r a => row z i a.1 r a.2
  let X := M * W
  have hX (j) : X * k.u j = row z i j := by
    have hX : X * k.U = M := by rw [show X = M * W from rfl, Matrix.mul_assoc, hw, Matrix.mul_one]
    ext r c
    exact congrFun₂ hX r ⟨j, c⟩
  have hX' : (1 - k.u i * X) * (1 + k.u i * X) = 1 := by
    have sq : (k.u i * X) * (k.u i * X) = 0 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc X, hX, row_self, Matrix.zero_mul, Matrix.mul_zero]
    rw [sub_mul, one_mul, mul_add, sq, mul_one, add_zero, add_sub_cancel_right]
  refine ⟨Units.mkOfMulEqOne _ _ hX' * k i, fun j => ?_⟩
  change (((k i)⁻¹).val * (1 + k.u i * X)) * _ = _
  have hu : ((k i)⁻¹).val * k.u i = b.inc R i := by
    rw [u, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  rw [mul_add, mul_one, Matrix.add_mul, ← Matrix.mul_assoc, hu, Matrix.mul_assoc, hX]

section Map

variable (f : R →+* S) (k ht)

def map : b.Frames S := fun i => Units.map f.mapMatrix.toMonoidHom (k i)

lemma map_inc (i : b.Edge) : (b.inc R i).map f = b.inc S i := by
  ext; simp [inc, apply_ite f]

lemma map_u (i : b.Edge) : (k.u i).map f = (k.map f).u i := by
  rw [u, Matrix.map_mul, map_inc]; rfl

lemma map_v (i : b.Edge) : (k.v i).map f = (k.map f).v i := by
  have hm : (b.inc R i)ᵀ.map f = (b.inc S i)ᵀ := congrArg transpose (map_inc f i)
  rw [v, Matrix.map_mul, hm]; rfl

lemma map_cut (a : b.Cells) : f (k.cut a) = (k.map f).cut a :=
  congrFun₂ (show (k.v a.2.1.1 * k.u a.1).map f = (k.map f).v a.2.1.1 * (k.map f).u a.1 by
    rw [Matrix.map_mul, map_v, map_u]) a.2.2.1 a.2.2.2

lemma map_det : f (k.det ht) = (k.map f).det ht := by
  rw [det, f.map_det, det]
  congr 1
  ext i j
  exact congrFun₂ (k.map_u f ((b.colEquiv ht).symm j).1) i ((b.colEquiv ht).symm j).2

variable {k ht}
include h

lemma Shear.map : Shear (k.map f) (l.map f) (f ∘ z) := by
  intro i j
  have hr : (row z i j).map f = row (f ∘ z) i j := by
    ext
    by_cases h : j < i <;> simp [row, h]
  have hh := congrArg (Matrix.map · f) (h i j)
  rw [Matrix.map_add _ (map_add f), Matrix.map_mul, Matrix.map_mul, Matrix.map_mul,
    map_inc, hr, map_u] at hh
  exact hh

end Map
end OAI.NumberTheory.Langlands.LatticeModifications.Polygon.Frames
