module

public import OAI.NumberTheory.Langlands.MGL.MatrixGroupBasic

/-!
# Relations in GL

Diagonal, root, Weyl and transpose formulas.
-/

@[expose] public section

open scoped Matrix

namespace OAI.NumberTheory.Langlands.MGL

variable {n : ℕ} {R : Type} [CommRing R]
variable (a : Fin n → Rˣ) (w : Equiv.Perm (Fin n)) (g : MGL n R)

lemma diag_injective : Function.Injective (diag (n := n) (R := R)) := by
  intro a b h
  ext i
  simpa using congrArg (fun x => x.val i i) h

lemma diag_const (z : Rˣ) :
    diag (fun _ : Fin n => z) = scalar (Fin n) z := Units.ext rfl

lemma diag_mul_apply (i j : Fin n) :
    (diag a * g).val i j = (a i).val * g.val i j := by simp

lemma mul_diag_apply (i j : Fin n) :
    (g * diag a).val i j = g.val i j * (a j).val := by simp

lemma diag_conj_apply (i j : Fin n) :
    (diag a * g * (diag a)⁻¹).val i j = (a i / a j).val * g.val i j := by
  rw [← map_inv, mul_diag_apply, diag_mul_apply, mul_right_comm]
  simp [div_eq_mul_inv]

@[simp]
lemma det_diag : det (diag a) = ∏ i, a i := by
  ext
  change (diag a).val.det = _
  simp

@[simp]
lemma transpose_diag : transpose (diag a) = diag a :=
  Units.ext (Matrix.diagonal_transpose ..)

@[simp]
lemma transpose_scalar (z : Rˣ) : transpose (scalar (Fin n) z) = scalar (Fin n) z := by
  rw [← diag_const, transpose_diag]

@[simp]
lemma det_transpose : det (transpose g) = det g :=
  Units.ext (Matrix.det_transpose g.val)

@[simp]
lemma det_contragredient : det (contragredient g) = (det g)⁻¹ := by
  simp [contragredient_apply]

@[simp]
lemma contragredient_diag : contragredient (diag a) = (diag a)⁻¹ := by
  rw [contragredient_apply, transpose_inv, transpose_diag]

@[simp]
lemma contragredient_scalar (z : Rˣ) :
    contragredient (scalar (Fin n) z) = (scalar (Fin n) z)⁻¹ := by
  rw [contragredient_apply, transpose_inv, transpose_scalar]

lemma weyl_mul_apply (i j : Fin n) :
    (weyl R w * g).val i j = g.val (w⁻¹ i) j := by
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single (w⁻¹ i)]
  · simp [weyl_apply]
  · intro k _ hk
    have : i ≠ w k := by rintro rfl; simp at hk
    simp [weyl_apply, this]
  · simp

lemma mul_weyl_apply (i j : Fin n) :
    (g * weyl R w).val i j = g.val i (w j) := by
  simp [Matrix.mul_apply, weyl_apply]

lemma weyl_conj_apply (i j : Fin n) :
    (weyl R w * g * (weyl R w)⁻¹).val i j = g.val (w⁻¹ i) (w⁻¹ j) := by
  rw [← map_inv, mul_weyl_apply, weyl_mul_apply]

lemma weyl_conj_diag :
    weyl R w * diag a * (weyl R w)⁻¹ = diag (a ∘ ⇑(w⁻¹)) := by
  ext
  rw [weyl_conj_apply]
  simp [Matrix.diagonal_apply]

lemma weyl_mul_diag :
    weyl R w * diag a = diag (a ∘ ⇑(w⁻¹)) * weyl R w := by
  rw [← weyl_conj_diag, inv_mul_cancel_right]

@[simp]
lemma transpose_weyl : transpose (weyl R w) = (weyl R w)⁻¹ := by
  rw [← map_inv]
  ext
  rw [val_transpose, Matrix.transpose_apply, weyl_apply, weyl_apply]
  simp only [Equiv.Perm.eq_inv_iff_eq, eq_comm]

@[simp]
lemma contragredient_weyl : contragredient (weyl R w) = weyl R w := by
  simp [contragredient_apply, transpose_inv]

@[simp]
lemma inv_long : (long n R)⁻¹ = long n R := by
  rw [long, ← map_inv]
  rfl

@[simp]
lemma long_mul_long : long n R * long n R = 1 := by
  exact mul_eq_one_iff_inv_eq.mpr inv_long

@[simp]
lemma transpose_long : transpose (long n R) = long n R := by
  rw [long, transpose_weyl, ← long, inv_long]

@[simp]
lemma contragredient_long : contragredient (long n R) = long n R :=
  contragredient_weyl _

lemma long_mul_apply (i j : Fin n) : (long n R * g).val i j = g.val i.rev j :=
  weyl_mul_apply Fin.revPerm _ _ _

lemma mul_long_apply (i j : Fin n) : (g * long n R).val i j = g.val i j.rev :=
  mul_weyl_apply Fin.revPerm _ _ _

lemma long_mul_diag :
    long n R * diag a = diag (a ∘ Fin.rev) * long n R :=
  weyl_mul_diag _ Fin.revPerm

section Root

variable {i j : Fin n} (h : i ≠ j) (x : R)

@[simp]
lemma det_root : det (root h x) = 1 :=
  Units.ext (Matrix.det_transvection_of_ne _ _ h x)

@[simp]
lemma transpose_root : transpose (root h x) = root h.symm x := by
  apply Units.ext
  simp [Matrix.transvection]

@[simp]
lemma contragredient_root : contragredient (root h x) = root h.symm (-x) := by
  rw [contragredient_apply, ← root_neg, transpose_root]

lemma root_apply (k l : Fin n) :
    (root h x).val k l =
      (if k = l then 1 else 0) + if k = i ∧ l = j then x else 0 := by
  simp [Matrix.transvection, Matrix.single, Matrix.one_apply, eq_comm]

lemma root_apply_same : (root h x).val i j = x := by rw [root_apply]; simp [h]

lemma root_injective : Function.Injective (root h (R := R)) :=
  Function.LeftInverse.injective (g := fun g : MGL n R => g.val i j) (root_apply_same h)

lemma diag_conj_root :
    diag a * root h x * (diag a)⁻¹ = root h ((a i / a j).val * x) := by
  ext k l
  rw [diag_conj_apply, root_apply, root_apply, mul_add]
  congr 1
  · split
    · subst l; simp
    · simp
  · split
    · rename_i e; obtain ⟨rfl,rfl⟩ := e; rfl
    · simp

lemma diag_mul_root :
    diag a * root h x = root h ((a i / a j).val * x) * diag a := by
  rw [← diag_conj_root, inv_mul_cancel_right]

lemma weyl_conj_root :
    weyl R w * root h x * (weyl R w)⁻¹ = root (w.injective.ne h) x := by
  ext k l
  rw [weyl_conj_apply, root_apply, root_apply]
  obtain ⟨k,rfl⟩ := w.surjective k
  obtain ⟨l,rfl⟩ := w.surjective l
  simp

lemma weyl_mul_root :
    weyl R w * root h x = root (w.injective.ne h) x * weyl R w := by
  rw [← weyl_conj_root, inv_mul_cancel_right]

end Root

end OAI.NumberTheory.Langlands.MGL
