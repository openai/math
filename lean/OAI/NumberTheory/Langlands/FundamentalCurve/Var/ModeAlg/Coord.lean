module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.MatrixDefs
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Coordinates and blocks
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg

open Matrix
open scoped Analysis.Langlands.Frobenius BlockNorm

variable (M : ModeAlg) {ι κ τ : Type}


@[simp] lemma mem_herm (X : M.Sq ι) : X ∈ M.herm ι ↔ X.IsHermitian := Iff.rfl

@[simp] lemma basis_apply [DecidableEq ι] (i j : ι) :
    M.basis i j = if j = i then 1 else 0 := by
  unfold basis; split <;> simp [*]

@[simp] lemma entry_apply [DecidableEq κ] (f : ι → κ) (k i) :
    M.entry f k i = if k = f i then 1 else 0 :=
  M.basis_apply _ _

@[simp] lemma ofCols_apply (x : κ → M.Probe ι) (i j) :
    M.ofCols x i j = x j i := rfl

@[simp] lemma col_apply (x : M.Probe ι) (i j) : M.col x i j = x i := rfl

@[simp] lemma twin_apply (x : M.Mat) (i j) : M.twin x i j = x := rfl

lemma sandwich_apply [Fintype κ] (F : M.Rect ι κ) (X) :
    M.sandwich F X = F * X * Fᴴ := rfl

lemma hermitian_sandwich [Fintype κ] (F : M.Rect ι κ)
    {X : M.Sq κ} (hX : X.IsHermitian) : (M.sandwich F X).IsHermitian := by
  simp [sandwich_apply, IsHermitian, hX.eq, Matrix.mul_assoc]

lemma sandwich_sandwich [Fintype κ] [Fintype τ] (F : M.Rect ι κ)
    (G : M.Rect κ τ) (X) :
    M.sandwich F (M.sandwich G X) = M.sandwich (F * G) X := by
  simp [sandwich_apply, Matrix.mul_assoc]

section coordinate
variable [Fintype κ]

lemma mul_entry (X : M.Rect τ κ) (f : ι → κ) :
    X * M.entry f = X.submatrix id f := by
  classical
  ext i j : 1
  simp [mul_apply]

lemma entryH_mul (f : ι → κ) (X : M.Rect κ τ) :
    (M.entry f)ᴴ * X = X.submatrix f id := by
  classical
  ext i j : 1
  simp [mul_apply, apply_ite (star)]

lemma entryH_mulVec (f : ι → κ) (x : M.Probe κ) :
    (M.entry f)ᴴ *ᵥ x = x ∘ f := by
  classical
  ext i : 1
  simp [mulVec, dotProduct, apply_ite (star)]

lemma entry_mul_entry (f : κ → τ) (g : ι → κ) :
    M.entry f * M.entry g = M.entry (f ∘ g) := by
  rw [M.mul_entry]; rfl

lemma entryH_mul_entry [DecidableEq ι] {f : ι → κ} (hf : Function.Injective f) :
    (M.entry f)ᴴ * M.entry f = 1 := by
  classical
  rw [M.entryH_mul]
  ext i j : 1
  simp [one_apply, hf.eq_iff]

lemma sandwich_entryH (f : ι → κ) (X) :
    M.sandwich (M.entry f)ᴴ X = X.submatrix f f := by
  rw [sandwich_apply, M.entryH_mul, conjTranspose_conjTranspose, M.mul_entry]
  rfl

lemma submatrix_eq_mul {ρ : Type} [Fintype τ] (X : M.Rect κ τ)
    (f : ι → κ) (g : ρ → τ) :
    X.submatrix f g = (M.entry f)ᴴ * X * M.entry g := by
  rw [M.entryH_mul, M.mul_entry]; rfl

lemma mulVec_basis (X : M.Rect τ κ) (i : κ) :
    X *ᵥ M.basis i = fun j => X j i := by
  classical
  ext j : 1
  simp [mulVec, dotProduct]

lemma mul_ofCols (X : M.Rect τ κ) (x : ι → M.Probe κ) :
    X * M.ofCols x = M.ofCols (fun i => X *ᵥ x i) := rfl

lemma col_mulVec (X : M.Rect τ κ) (x : M.Probe κ) :
    M.col (X *ᵥ x) = X * M.col x := rfl

end coordinate

@[simp] lemma entry_id [DecidableEq ι] : M.entry (@id ι) = 1 := by
  ext i j : 1; simp [one_apply]

@[simp] lemma ofCols_basis [DecidableEq ι] : M.ofCols (M.basis (ι := ι)) = 1 :=
  M.entry_id

section twin

@[simp] lemma twin_zero : M.twin 0 = 0 := rfl
@[simp] lemma twin_add (x y) : M.twin (x+y) = M.twin x + M.twin y := rfl
@[simp] lemma twin_sub (x y) : M.twin (x-y) = M.twin x - M.twin y := rfl
@[simp] lemma twin_smul (r : ℝ) (x) : M.twin (r • x) = r • M.twin x := rfl

@[simp] lemma twin_one : M.twin 1 = 1 := by
  ext ⟨⟩ ⟨⟩ : 1; simp

lemma twin_mul (x y) : M.twin (x*y) = M.twin x * M.twin y := by
  ext i j : 1; simp [mul_apply]

lemma twin_star (x) : M.twin (star x) = (M.twin x)ᴴ := rfl

lemma twin_injective : Function.Injective M.twin := fun _ _ h =>
  congrArg (fun X : M.Sq Unit => X () ()) h

@[simp] lemma twin_apply_unit (X : M.Sq Unit) : M.twin (X () ()) = X := rfl

end twin

section blocks

lemma entry_inl [DecidableEq ι] :
    M.entry (@Sum.inl ι κ) = fromRows 1 0 := by
  classical
  ext (i|i) j : 1 <;> simp [one_apply]

lemma entry_inr [DecidableEq κ] :
    M.entry (@Sum.inr ι κ) = fromRows 0 1 := by
  classical
  ext (i|i) j : 1 <;> simp [one_apply]

lemma entry_sumElim (f : ι → τ) (g : κ → τ) :
    M.entry (Sum.elim f g) = fromCols (M.entry f) (M.entry g) := by
  ext i (j|j) : 1 <;> rfl

lemma col_sumElim (x : M.Probe ι) (y : M.Probe κ) :
    M.col (Sum.elim x y) = fromRows (M.col x) (M.col y) := by
  ext (i|i) j : 1 <;> rfl

variable (D D' : M.Sq ι) (B B' : M.Rect ι κ) (C C' : M.Sq κ)

@[simp] lemma hermitian_attach :
    (M.attach D B C).IsHermitian ↔ D.IsHermitian ∧ C.IsHermitian := by
  simp [attach, IsHermitian, fromBlocks_conjTranspose, fromBlocks_inj]

lemma attach_swap :
    (M.attach D B C).submatrix Sum.swap Sum.swap = M.attach C Bᴴ D := by
  simp [attach]

@[simp] lemma attach_zero : M.attach (0 : M.Sq ι) 0 (0 : M.Sq κ) = 0 := by
  simp [attach]

@[simp] lemma attach_one [DecidableEq ι] [DecidableEq κ] :
    M.attach (1 : M.Sq ι) 0 (1 : M.Sq κ) = 1 := by
  simp [attach, fromBlocks_one]

lemma attach_add :
    M.attach (D + D') (B + B') (C + C') = M.attach D B C + M.attach D' B' C' := by
  ext (i|i) (j|j) : 1 <;> simp [attach]

lemma attach_sub :
    M.attach (D - D') (B - B') (C - C') = M.attach D B C - M.attach D' B' C' := by
  ext (i|i) (j|j) : 1 <;> simp [attach]

lemma attach_smul (r : ℝ) :
    M.attach (r • D) (r • B) (r • C) = r • M.attach D B C := by
  ext (i|i) (j|j) : 1 <;> simp [attach]

lemma attach_zero_block :
    M.attach D 0 C = fromBlocks D 0 0 C := by simp [attach]

lemma attach_toBlocks {X : M.Sq (ι ⊕ κ)} (h : X.IsHermitian) :
    M.attach X.toBlocks₁₁ X.toBlocks₁₂ X.toBlocks₂₂ = X := by
  ext (i|i) (j|j) : 1
  · rfl
  · rfl
  · exact h.apply _ _
  · rfl

lemma submatrix_sumElim {X : M.Sq τ} (h : X.IsHermitian) (f : ι → τ) (g : κ → τ) :
    X.submatrix (Sum.elim f g) (Sum.elim f g) =
      M.attach (X.submatrix f f) (X.submatrix f g) (X.submatrix g g) :=
  (M.attach_toBlocks (h.submatrix (Sum.elim f g))).symm

lemma attach_submatrix {ρ : Type} (f : τ → ι) (g : ρ → κ) :
    (M.attach D B C).submatrix (Sum.map f g) (Sum.map f g) =
      M.attach (D.submatrix f f) (B.submatrix f g) (C.submatrix g g) := by
  ext (i|i) (j|j) : 1 <;> rfl

@[simp] lemma attach_inl_inl :
    (M.attach D B C).submatrix Sum.inl Sum.inl = D := rfl

@[simp] lemma toBlocks₁₁_attach : (M.attach D B C).toBlocks₁₁ = D := rfl

@[simp] lemma attach_inl_inr :
    (M.attach D B C).submatrix Sum.inl Sum.inr = B := rfl

@[simp] lemma toBlocks₁₂_attach : (M.attach D B C).toBlocks₁₂ = B := rfl

@[simp] lemma attach_inr_inl :
    (M.attach D B C).submatrix Sum.inr Sum.inl = Bᴴ := rfl

@[simp] lemma toBlocks₂₁_attach : (M.attach D B C).toBlocks₂₁ = Bᴴ := rfl

@[simp] lemma attach_inr_inr :
    (M.attach D B C).submatrix Sum.inr Sum.inr = C := rfl

@[simp] lemma toBlocks₂₂_attach : (M.attach D B C).toBlocks₂₂ = C := rfl

end blocks
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg
