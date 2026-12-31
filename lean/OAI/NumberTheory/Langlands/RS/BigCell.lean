module

public import OAI.NumberTheory.Langlands.RS.Plucker
public import OAI.NumberTheory.Langlands.MGL.Two

/-!
# Big-cell criterion for binary flags
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.RS

open GroupTheory.Langlands

open MGL

variable {n : ℕ} (s : Blocks n Bool) {K : Type} [Field K]

/-- Top-left principal minor is nonzero. -/
def InCell (g : MGL n K) : Prop := plucker s g (s.coord false) ≠ 0

lemma inCell_one : InCell s (1 : MGL n K) := by
  have h : (1 : MGL n K).val.submatrix (s.coord false) (s.coord false) = 1 := by
    ext
    simp [Matrix.one_apply, s.coord_inj]
  rw [InCell, plucker, h, Matrix.det_one]
  exact one_ne_zero

lemma inCell_map {L : Type} [Field L] (f : K →+* L) (g : MGL n K) :
    InCell s (MGL.map f g) ↔ InCell s g := by
  simp [InCell, plucker_map]

lemma inCell_lower_mul (p : s.lower K) (g : MGL n K) :
    InCell s (p.1 * g) ↔ InCell s g := by
  rw [InCell, plucker_lower_mul, mul_ne_zero_iff, and_iff_right (Units.ne_zero _)]
  rfl

lemma inCell_transpose (g : MGL n K) :
    InCell s g.transpose ↔ InCell s g := by
  change (g.val.submatrix _ _).transpose.det ≠ 0 ↔ _
  rw [Matrix.det_transpose]
  rfl

lemma inCell_mul_unip (g : MGL n K) (u : unip n K) :
    InCell s (g * u.1) ↔ InCell s g := by
  have hl : u.1.transpose ∈ s.lower K := by
    rw [s.mem_lower_iff_transpose, transpose_transpose]
    exact s.borel_le_parabolic (unip_le_borel u.2)
  rw [← inCell_transpose, transpose_mul]
  exact (inCell_lower_mul s ⟨_,hl⟩ _).trans (inCell_transpose ..)

lemma exists_unip_of_inCell {a b} (h : a+b=n) (g : MGL n K)
    (hg : InCell (Blocks.bin a b h) g) :
    ∃ u : unip n K,
      leftMk ((Blocks.bin a b h).lower K) g = leftMk _ u.1 := by
  let s := Blocks.bin a b h
  let A : Matrix (Fin a) (Fin a) K := s.slice g.val false false
  let B : Matrix (Fin a) (Fin b) K := s.slice g.val false true
  let X := A⁻¹ * B
  have hx : A * X = B := by
    rw [show X = A⁻¹ * B from rfl, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hg), Matrix.one_mul]
  refine ⟨⟨rad₂ a b h X, s.unipotent_le_unip (rad₂_mem_unipotent h X)⟩, leftMk_eq.mpr ?_⟩
  have h0 : s.slice (g * (rad₂ a b h X)⁻¹).val false true = 0 := by
    rw [← rad₂_neg, Units.val_mul, s.slice_mul, Fintype.sum_bool,
      slice_rad₂_ur, slice_rad₂_lr]
    change B * 1 + A * -X = 0
    rw [Matrix.mul_one, Matrix.mul_neg, hx, add_neg_cancel]
  exact (lower_iff_entries s _).mpr fun i j => Matrix.ext_iff.mpr h0 i j

end OAI.NumberTheory.Langlands.RS
