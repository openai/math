module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Coord

/-!
# Trace pairing and probes
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg

open Matrix
open scoped Analysis.Langlands.Frobenius BlockNorm

variable (M : ModeAlg) {ι κ τ : Type}


section theta

lemma theta_apply (x) : M.theta x = x.val.trace.re / M.n := rfl

@[simp] lemma theta_one : M.theta 1 = 1 := by
  simp [M.theta_apply, M.n_pos.ne']

@[simp] lemma theta_star (x) : M.theta (star x) = M.theta x := by
  change x.valᴴ.trace.re / _ = _
  simp [M.theta_apply]

lemma theta_mul_comm (x y) : M.theta (x * y) = M.theta (y * x) := by
  change (x.val * y.val).trace.re / _ = _
  rw [trace_mul_comm]; rfl

end theta

section tr

variable [Fintype ι]

lemma tr_apply (X : M.Sq ι) : M.tr X = M.theta X.trace := rfl

lemma tr_eq_sum (X : M.Sq ι) : M.tr X = ∑ i, M.theta (X i i) := by
  simp [tr_apply, trace]

@[simp] lemma tr_one [DecidableEq ι] :
    M.tr (1 : M.Sq ι) = Fintype.card ι := by
  simp [M.tr_eq_sum]

@[simp] lemma tr_conjTranspose (X : M.Sq ι) : M.tr Xᴴ = M.tr X := by
  simp [M.tr_apply]

@[simp] lemma tr_star (X : M.Sq ι) : M.tr (star X) = M.tr X :=
  M.tr_conjTranspose _

lemma tr_mul_comm [Fintype κ] (X : M.Rect ι κ) (Y : M.Rect κ ι) :
    M.tr (X * Y) = M.tr (Y * X) := by
  simp only [M.tr_eq_sum, mul_apply, map_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => M.theta_mul_comm ..

@[simp] lemma tr_twin (x) : M.tr (M.twin x) = M.theta x := by simp [M.tr_eq_sum]

lemma tr_fromBlocks [Fintype κ] (A : M.Sq ι) (B C) (D : M.Sq κ) :
    M.tr (fromBlocks A B C D) = M.tr A + M.tr D := by
  simp [M.tr_eq_sum, Fintype.sum_sum_type]

lemma tr_attach [Fintype κ] (D : M.Sq ι) (B) (C : M.Sq κ) :
    M.tr (M.attach D B C) = M.tr D + M.tr C :=
  M.tr_fromBlocks ..

lemma tr_submatrix_equiv [Fintype κ] (X : M.Sq ι) (e : κ ≃ ι) :
    M.tr (X.submatrix e e) = M.tr X := by
  rw [M.tr_eq_sum, M.tr_eq_sum]
  exact e.sum_comp (fun i => M.theta (X i i))

lemma eval_apply (g X : M.Sq ι) : M.eval g X = M.tr (g * X) := rfl

lemma eval_comm (g X : M.Sq ι) : M.eval g X = M.eval X g := by
  rw [M.eval_apply, M.eval_apply]; exact M.tr_mul_comm g X

@[simp] lemma eval_one [DecidableEq ι] (g : M.Sq ι) : M.eval g 1 = M.tr g := by
  simp [M.eval_apply]

@[simp] lemma one_eval [DecidableEq ι] (X : M.Sq ι) : M.eval 1 X = M.tr X := by
  simp [M.eval_apply]

lemma eval_conjTranspose (g X : M.Sq ι) :
    M.eval g Xᴴ = M.eval gᴴ X := by
  rw [M.eval_apply, ← M.tr_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
  exact M.tr_mul_comm ..

lemma eval_sandwich [Fintype κ] (g : M.Sq ι) (F : M.Rect ι κ) (X) :
    M.eval g (M.sandwich F X) = M.eval (M.sandwich Fᴴ g) X := by
  rw [M.eval_apply, sandwich_apply, ← Matrix.mul_assoc, M.tr_mul_comm]
  simp [M.eval_apply, sandwich_apply, Matrix.mul_assoc]

lemma eval_submatrix [Fintype κ] (g : M.Sq κ) (X : M.Sq ι) (f : κ → ι) :
    M.eval g (X.submatrix f f) = M.eval (M.sandwich (M.entry f) g) X := by
  rw [← M.sandwich_entryH, M.eval_sandwich, conjTranspose_conjTranspose]

lemma eval_reindex [Fintype κ] (g X : M.Sq ι) (e : κ ≃ ι) :
    M.eval (g.submatrix e e) (X.submatrix e e) = M.eval g X := by
  rw [M.eval_apply, M.eval_apply, submatrix_mul_equiv, M.tr_submatrix_equiv]

lemma eval_fromBlocks_zero [Fintype κ] (g : M.Sq (ι ⊕ κ)) (X : M.Sq ι) (Y : M.Sq κ) :
    M.eval g (fromBlocks X 0 0 Y) = M.eval g.toBlocks₁₁ X + M.eval g.toBlocks₂₂ Y := by
  rw [← fromBlocks_toBlocks g, M.eval_apply, fromBlocks_multiply, M.tr_fromBlocks]
  simp [M.eval_apply]

@[simp] lemma zero_eval : M.eval (0 : M.Sq ι) = 0 := by
  ext; simp [M.eval_apply]

lemma add_eval (g h : M.Sq ι) : M.eval (g + h) = M.eval g + M.eval h := by
  ext; simp [M.eval_apply, Matrix.add_mul]

lemma sub_eval (g h : M.Sq ι) : M.eval (g - h) = M.eval g - M.eval h := by
  ext; simp [M.eval_apply, Matrix.sub_mul]

lemma smul_eval (r : ℝ) (g : M.Sq ι) : M.eval (r • g) = r • M.eval g := by
  ext; simp [M.eval_apply]

def pairing : M.Sq ι →ₗ[ℝ] M.Sq ι →ₗ[ℝ] ℝ where
  toFun := M.eval
  map_add' := M.add_eval
  map_smul' := M.smul_eval

@[simp] lemma pairing_apply (g : M.Sq ι) : M.pairing g = M.eval g := rfl

lemma sum_eval (s : Finset κ) (g : κ → M.Sq ι) : M.eval (∑ i ∈ s, g i) = ∑ i ∈ s, M.eval (g i) :=
  map_sum M.pairing ..

end tr

section square

variable (x y : M.Probe ι)

@[simp] lemma dyad_apply (i j) : M.dyad x y i j = x i * star (y j) := rfl
@[simp] lemma square_apply (i j) : M.square x i j = x i * star (x j) := rfl

lemma dyad_col : M.dyad x y = M.col x * (M.col y)ᴴ := by
  ext i j : 1
  simp [mul_apply]

lemma square_col : M.square x = M.col x * (M.col x)ᴴ :=
  M.dyad_col ..

@[simp] lemma dyad_self : M.dyad x x = M.square x := rfl

@[simp] lemma conjTranspose_dyad : (M.dyad x y)ᴴ = M.dyad y x := by
  simp [M.dyad_col]

@[simp] lemma conjTranspose_square : (M.square x)ᴴ = M.square x :=
  M.conjTranspose_dyad ..

lemma hermitian_square : (M.square x).IsHermitian := M.conjTranspose_square x

@[simp] lemma square_zero : M.square (0 : M.Probe ι) = 0 := by
  ext i j : 1; simp

lemma square_smul (r : ℝ) : M.square (r • x) = r ^ 2 • M.square x := by
  ext i j : 1
  simp [smul_smul, sq]

lemma square_add :
    M.square (x+y) = M.square x + M.square y + M.dyad x y + M.dyad y x := by
  ext i j : 1
  simp [add_mul, mul_add]
  abel

lemma square_sub :
    M.square (x-y) = M.square x + M.square y - M.dyad x y - M.dyad y x := by
  ext i j : 1
  simp [sub_mul, mul_sub]
  abel

lemma dyad_mulVec [Fintype ι] (F : M.Rect κ ι) :
    M.dyad (F *ᵥ x) (F *ᵥ y) = M.sandwich F (M.dyad x y) := by
  rw [M.dyad_col, M.dyad_col]
  simp [M.col_mulVec, sandwich_apply, Matrix.mul_assoc]

lemma square_mulVec [Fintype ι] (F : M.Rect κ ι) :
    M.square (F *ᵥ x) = M.sandwich F (M.square x) :=
  M.dyad_mulVec ..

lemma dyad_basis [DecidableEq ι] (i j : ι) :
    M.dyad (M.basis i) (M.basis j) = single i j 1 := by
  ext k l : 1
  by_cases h : k = i
  · subst k; simp [single, eq_comm, apply_ite (star)]
  · simp [single, h, Ne.symm h]

lemma square_basis [DecidableEq ι] (i : ι) :
    M.square (M.basis i) = single i i 1 := M.dyad_basis ..

lemma sum_square [Fintype κ] (z : κ → M.Probe ι) :
    ∑ i, M.square (z i) = M.ofCols z * (M.ofCols z)ᴴ := by
  ext i j : 1
  simp [Matrix.sum_apply, mul_apply]

lemma sum_square_basis [Fintype ι] [DecidableEq ι] :
    ∑ i : ι, M.square (M.basis i) = 1 := by
  rw [M.sum_square]
  simp

lemma square_comp (f : κ → ι) : M.square (x ∘ f) = (M.square x).submatrix f f := rfl

end square

section mix

variable [Fintype ι] (g : M.Sq ι) (x y : M.Probe ι)

lemma twin_mix : M.twin (M.mix g x y) = (M.col x)ᴴ * g * M.col y := by
  ext i j : 1
  simp [mix, mul_apply, Finset.sum_mul]
  exact Finset.sum_comm

lemma eval_dyad : M.eval g (M.dyad x y) = M.theta (M.mix g y x) := by
  rw [← M.tr_twin, M.twin_mix, M.eval_apply, M.dyad_col, ← Matrix.mul_assoc,
    M.tr_mul_comm, ← Matrix.mul_assoc]

lemma eval_square : M.eval g (M.square x) = M.theta (M.mix g x x) :=
  M.eval_dyad ..

lemma star_mix : star (M.mix g x y) = M.mix gᴴ y x := by
  apply M.twin_injective
  simp [M.twin_mix, M.twin_star, Matrix.mul_assoc]

@[simp] lemma mix_basis (i j : ι) : M.mix g (M.basis i) (M.basis j) = g i j := by
  classical
  simp [mix, apply_ite (star)]

@[simp] lemma eval_square_basis (i : ι) :
    M.eval g (M.square (M.basis i)) = M.theta (g i i) := by simp [M.eval_square]

lemma mix_mulVec [Fintype κ] (F : M.Rect ι κ) (u v : M.Probe κ) :
    M.mix g (F *ᵥ u) (F *ᵥ v) = M.mix (M.sandwich Fᴴ g) u v := by
  apply M.twin_injective
  simp [M.twin_mix, M.col_mulVec, sandwich_apply, Matrix.mul_assoc]

lemma mix_submatrix [Fintype κ] (f : κ → ι) (u v : M.Probe κ) :
    M.mix (g.submatrix f f) u v = M.mix g (M.entry f *ᵥ u) (M.entry f *ᵥ v) := by
  rw [M.mix_mulVec, M.sandwich_entryH]

end mix

section cost
variable [Fintype ι]

lemma tr_square_square {g : M.Sq ι} (h : g.IsHermitian) (x y) :
    M.tr (g * M.square x * g * M.square y) = M.normSq (M.mix g x y) := by
  rw [normSq, M.star_mix, h.eq, ← M.tr_twin, M.twin_mul, M.twin_mix, M.twin_mix]
  rw [M.square_col, M.square_col, ← Matrix.mul_assoc, M.tr_mul_comm]
  simp only [Matrix.mul_assoc]

lemma cost_square {g : M.Sq ι} (h : g.IsHermitian) (x y) :
    M.cost g (M.square x) (M.square y) =
      M.eval g (M.square x) * M.eval g (M.square y) -
        M.a⁻¹ * M.normSq (M.mix g x y) := by
  rw [cost, M.tr_square_square h]

lemma cost_comm (g X Y : M.Sq ι) : M.cost g X Y = M.cost g Y X := by
  rw [cost, cost, mul_comm, Matrix.mul_assoc (g*X), M.tr_mul_comm, ← Matrix.mul_assoc]

lemma cost_sandwich [Fintype κ] (g : M.Sq ι) (F : M.Rect ι κ) (X Y) :
    M.cost g (M.sandwich F X) (M.sandwich F Y) = M.cost (M.sandwich Fᴴ g) X Y := by
  rw [cost, M.eval_sandwich, M.eval_sandwich, M.sandwich_apply F Y,
    ← Matrix.mul_assoc, M.tr_mul_comm, cost]
  simp [sandwich_apply, Matrix.mul_assoc]

lemma cost_reindex [Fintype κ] (g X Y : M.Sq ι) (e : κ ≃ ι) :
    M.cost (g.submatrix e e) (X.submatrix e e) (Y.submatrix e e) = M.cost g X Y := by
  simp [cost, M.eval_reindex, submatrix_mul_equiv, M.tr_submatrix_equiv]

lemma cost_add (g X Y Z : M.Sq ι) :
    M.cost g X (Y + Z) = M.cost g X Y + M.cost g X Z := by
  simp [cost, Matrix.mul_add]
  ring

lemma cost_smul (g X Y : M.Sq ι) (r : ℝ) :
    M.cost g X (r • Y) = r * M.cost g X Y := by
  simp [cost]
  ring

def costPairing (g : M.Sq ι) : M.Sq ι →ₗ[ℝ] M.Sq ι →ₗ[ℝ] ℝ where
  toFun X := { toFun := M.cost g X
               map_add' := M.cost_add g X
               map_smul' := fun _ _ => M.cost_smul .. }
  map_add' X Y := LinearMap.ext fun Z =>
    show M.cost g (X + Y) Z = M.cost g X Z + M.cost g Y Z by
      rw [M.cost_comm, M.cost_add, M.cost_comm g Z, M.cost_comm g Z]
  map_smul' r X := LinearMap.ext fun Z =>
    show M.cost g (r • X) Z = r * M.cost g X Z by
      rw [M.cost_comm, M.cost_smul, M.cost_comm g Z]

@[simp] lemma costPairing_apply (g X Y : M.Sq ι) :
    M.costPairing g X Y = M.cost g X Y := rfl

end cost
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg
