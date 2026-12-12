module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Block
public import OAI.NumberTheory.Transcendence.Groups.Affine.Regular

/-! Block diagonal is regular. -/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix

variable {ι : Type} [DecidableEq ι]

@[fun_prop]
theorem Regular.matrix_blockDiagonal' {d e : ι → Type} {X : Type} [Preaffine X]
    {A : ∀ i, X → Matrix (d i) (e i) ℂ} (h : ∀ i, Regular (A i)) :
    Regular (fun x => blockDiagonal' fun i => A i x) := by
  apply regular_matrix
  rintro ⟨i,a⟩ ⟨j,b⟩
  rcases eq_or_ne i j with rfl | hne
  · simp only [blockDiagonal'_apply_eq]
    exact (h _).matrix_apply ..
  · simp_rw [blockDiagonal'_apply_ne _ _ _ hne]
    exact regular_const

variable {d : ι → Type} [Fintype ι] [∀ i, DecidableEq (d i)] [∀ i, Fintype (d i)]

@[fun_prop]
theorem regular_glBlock :
    Regular (glBlock (d := d) (R := ℂ)) := by
  apply regular_units_iff.mpr
  simp only [glBlock_val, glBlock_inv_val]
  exact ⟨.matrix_blockDiagonal' fun i => (regular_apply i).units_val,
    .matrix_blockDiagonal' fun i => (regular_apply i).inv.units_val⟩

end OAI.NumberTheory.Transcendence.Groups
