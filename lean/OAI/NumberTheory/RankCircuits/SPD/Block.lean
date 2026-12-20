module

public import OAI.NumberTheory.RankCircuits.SPD.Chord
public import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Reindexing and blocks

Matrix and GL operations and SPD block formulas.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SPD
open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

variable {m : Type*} [Fintype m] [DecidableEq m]

section
variable {R : Type*} [Ring R]

def glBlock (g : GL n R) (h : GL m R) : GL (n ⊕ m) R where
  val := fromBlocks g.val 0 0 h.val
  inv := fromBlocks g⁻¹.val 0 0 h⁻¹.val
  val_inv := by simp [fromBlocks_multiply]
  inv_val := by simp [fromBlocks_multiply]

theorem val_glBlock (g : GL n R) (h : GL m R) :
    (glBlock g h).val = fromBlocks g.val 0 0 h.val := rfl

theorem inv_glBlock (g : GL n R) (h : GL m R) :
    (glBlock g h)⁻¹ = glBlock g⁻¹ h⁻¹ := Units.ext rfl

def upperGL (X : Matrix n m R) : GL (n ⊕ m) R where
  val := fromBlocks 1 X 0 1
  inv := fromBlocks 1 (-X) 0 1
  val_inv := by simp [fromBlocks_multiply]
  inv_val := by simp [fromBlocks_multiply]

theorem val_upperGL (X : Matrix n m R) :
    (upperGL X).val = fromBlocks 1 X 0 1 := rfl

theorem upperGL_add (X Y : Matrix n m R) :
    upperGL (X + Y) = upperGL X * upperGL Y :=
  Units.ext (by simp [val_upperGL, fromBlocks_multiply, add_comm])

@[simp] theorem upperGL_zero : upperGL (0 : Matrix n m R) = 1 :=
  Units.ext (by simp [val_upperGL])

theorem inv_upperGL (X : Matrix n m R) : (upperGL X)⁻¹ = upperGL (-X) := Units.ext rfl

theorem upperGL_glBlock (X : Matrix n m R) (g : GL n R) (h : GL m R) :
    upperGL X * glBlock g h = glBlock g h * upperGL (g⁻¹.val * X * h.val) := by
  apply Units.ext
  simp [val_upperGL, val_glBlock, fromBlocks_multiply, ← Matrix.mul_assoc]

def lowerGL (X : Matrix m n R) : GL (n ⊕ m) R where
  val := fromBlocks 1 0 X 1
  inv := fromBlocks 1 0 (-X) 1
  val_inv := by simp [fromBlocks_multiply]
  inv_val := by simp [fromBlocks_multiply]

theorem val_lowerGL (X : Matrix m n R) :
    (lowerGL X).val = fromBlocks 1 0 X 1 := rfl

def glReindex (e : n ≃ m) : GL n R ≃* GL m R :=
  Units.mapEquiv (reindexRingEquiv R e).toMulEquiv

theorem val_glReindex (e : n ≃ m) (g : GL n R) :
    (glReindex e g).val = g.val.submatrix e.symm e.symm := rfl
end

/-! ## Principal submatrices; equivalences -/
section

omit [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

def restrict (p : SPD n) (e : m ↪ n) : SPD m :=
  ⟨p.mat.submatrix e e, p.posDef.submatrix e.injective⟩

theorem mat_restrict (p : SPD n) (e : m ↪ n) :
    (p.restrict e).mat = p.mat.submatrix e e := rfl

def relabel (p : SPD n) (e : n ≃ m) : SPD m := p.restrict e.symm.toEmbedding

theorem mat_relabel (p : SPD n) (e : n ≃ m) :
    (p.relabel e).mat = p.mat.submatrix e.symm e.symm := rfl

@[simp] theorem relabel_symm (p : SPD n) (e : n ≃ m) : (p.relabel e).relabel e.symm = p := by
  ext; simp [mat_relabel]
end

section
variable (p q : SPD n) (e : n ≃ m)

omit [DecidableEq n] [DecidableEq m] in
theorem eval_relabel (x : m → ℝ) : (p.relabel e).eval x = p.eval (x ∘ e) := by
  rw [eval, eval, mat_relabel, submatrix_mulVec_equiv, e.symm_symm]
  unfold dotProduct
  rw [← e.sum_comp]
  simp

theorem relabel_pull (g : GL n ℝ) :
    (p.pull g).relabel e = (p.relabel e).pull (glReindex e g) := by
  apply ext_eval
  intro x
  rw [eval_relabel, eval_pull, eval_pull, eval_relabel, val_glReindex, submatrix_mulVec_equiv]
  simp [Function.comp_def]

theorem gl_relabel : (p.relabel e).gl = glReindex e p.gl := Units.ext rfl

theorem inv_relabel : (p.relabel e)⁻¹ = p⁻¹.relabel e :=
  gl_injective (by simp [gl_relabel])

omit [Fintype n] [Fintype m] in
theorem relabel_diagE (a : n → ℝ) : (diagE a).relabel e = diagE (a ∘ e.symm) := by
  ext; simp [mat_relabel, mat_diagE, diagonal_apply]

theorem relabel_flat (g : GL n ℝ) (a : n → ℝ) :
    (flat g a).relabel e = flat (glReindex e g) (a ∘ e.symm) := by
  rw [flat, flat, relabel_pull, relabel_diagE]

theorem logdet_relabel : (p.relabel e).logdet = p.logdet := by
  simp [logdet, mat_relabel]

theorem chord_relabel (t : ℝ) :
    (p.relabel e).chord (q.relabel e) t = (p.chord q t).relabel e := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  simp only [relabel_flat, chord_flat]
  rfl

theorem dsq_relabel :
    (p.relabel e).dsq (q.relabel e) = p.dsq q := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  rw [relabel_flat, relabel_flat, dsq_flat, dsq_flat, ← e.sum_comp]
  simp
end

/-! ## Orthogonal blocks -/
variable (p : SPD n) (q : SPD m)

def block : SPD (n ⊕ m) := by
  refine ⟨fromBlocks p.mat 0 0 q.mat, ?_⟩
  obtain ⟨g,rfl⟩ := exists_pull_one p
  obtain ⟨h,rfl⟩ := exists_pull_one q
  simpa [mat_pull, val_glBlock, fromBlocks_transpose, fromBlocks_multiply] using
    ((1 : SPD (n ⊕ m)).pull (glBlock g h)).posDef

theorem mat_block : (p.block q).mat = fromBlocks p.mat 0 0 q.mat := rfl

theorem gl_block : (p.block q).gl = glBlock p.gl q.gl := Units.ext rfl

theorem inv_block : (p.block q)⁻¹ = p⁻¹.block q⁻¹ :=
  gl_injective (by simp [gl_block, inv_glBlock])

@[simp] theorem block_one : (1 : SPD n).block (1 : SPD m) = 1 :=
  SPD.ext (by simp [mat_block])

theorem eval_block (x : n → ℝ) (y : m → ℝ) :
    (p.block q).eval (Sum.elim x y) = p.eval x + q.eval y := by
  simp [eval, mat_block, fromBlocks_mulVec, dotProduct, Function.comp_def]

theorem pull_block (g : GL n ℝ) (h : GL m ℝ) :
    (p.block q).pull (glBlock g h) = (p.pull g).block (q.pull h) :=
  SPD.ext (by simp [mat_block, mat_pull, val_glBlock, fromBlocks_transpose, fromBlocks_multiply])

theorem block_diagE (a : n → ℝ) (b : m → ℝ) :
    (diagE a).block (diagE b) = diagE (Sum.elim a b) := by
  apply SPD.ext
  simp only [mat_block, mat_diagE, fromBlocks_diagonal]
  congr 1; ext (_|_) <;> rfl

theorem block_flat (g : GL n ℝ) (h : GL m ℝ) (a : n → ℝ) (b : m → ℝ) :
    (flat g a).block (flat h b) = flat (glBlock g h) (Sum.elim a b) := by
  unfold flat; rw [← pull_block, block_diagE]

theorem chord_block (p' : SPD n) (q' : SPD m) (t : ℝ) :
    (p.block q).chord (p'.block q') t = (p.chord p' t).block (q.chord q' t) := by
  obtain ⟨g,a,a',rfl,rfl⟩ := exists_flat p p'
  obtain ⟨h,b,b',rfl,rfl⟩ := exists_flat q q'
  simp only [block_flat, chord_flat]
  congr 1
  ext (_|_) <;> rfl

theorem dsq_block (p' : SPD n) (q' : SPD m) :
    (p.block q).dsq (p'.block q') = p.dsq p' + q.dsq q' := by
  obtain ⟨g,a,a',rfl,rfl⟩ := exists_flat p p'
  obtain ⟨h,b,b',rfl,rfl⟩ := exists_flat q q'
  simp [block_flat, dsq_flat]

theorem logdet_block : (p.block q).logdet = p.logdet + q.logdet := by
  unfold logdet
  rw [mat_block, det_fromBlocks_zero₂₁, Real.log_mul p.det_pos.ne' q.det_pos.ne']

/-! ## Upper block coordinates -/
variable (E : SPD (n ⊕ m))

section
omit [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

def first : SPD n := E.restrict .inl
def second : SPD m := E.restrict .inr

theorem mat_first : E.first.mat = E.mat.toBlocks₁₁ := rfl
theorem mat_second : E.second.mat = E.mat.toBlocks₂₂ := rfl

theorem mat_blocks :
    fromBlocks E.first.mat E.mat.toBlocks₁₂ E.mat.toBlocks₁₂ᵀ E.second.mat = E.mat := by
  have e : E.mat.toBlocks₁₂ᵀ = E.mat.toBlocks₂₁ :=
    Matrix.ext fun _ _ => E.symm ..
  rw [e]
  exact E.mat.fromBlocks_toBlocks
end

omit [DecidableEq n] [DecidableEq m] in
theorem eval_first (x : n → ℝ) : E.first.eval x = E.eval (Sum.elim x 0) := by
  simp [eval, dotProduct, mulVec, first, mat_restrict]

omit [DecidableEq n] [DecidableEq m] in
theorem eval_second (y : m → ℝ) : E.second.eval y = E.eval (Sum.elim 0 y) := by
  simp [eval, dotProduct, mulVec, second, mat_restrict]

variable (C : Matrix n m ℝ)

def upper : SPD (n ⊕ m) := (p.block q).pull (upperGL C)

theorem eval_upper (x : n → ℝ) (y : m → ℝ) :
    (p.upper q C).eval (Sum.elim x y) = p.eval (x + C *ᵥ y) + q.eval y := by
  simp [upper, eval_pull, val_upperGL, fromBlocks_mulVec, eval_block, Function.comp_def]

theorem eval_upper_inv (x : n → ℝ) (y : m → ℝ) :
    (p.upper q C)⁻¹.eval (Sum.elim x y) = p⁻¹.eval x + q⁻¹.eval (y - Cᵀ *ᵥ x) := by
  rw [upper, inv_pull, inv_block, eval_pull, val_star, inv_upperGL, val_upperGL]
  simp [fromBlocks_transpose, fromBlocks_mulVec, Function.comp_def, eval_block,
    neg_mulVec, sub_eq_add_neg, add_comm]

@[simp] theorem first_upper : (p.upper q C).first = p :=
  ext_eval fun x => by simp [eval_first, eval_upper]

@[simp] theorem second_upper_inv : (p.upper q C)⁻¹.second = q⁻¹ :=
  ext_eval fun y => by simp [eval_second, eval_upper_inv]

theorem pull_upper_upper (D : Matrix n m ℝ) :
    (p.upper q C).pull (upperGL D) = p.upper q (C+D) := by
  rw [upper, upper, pull_pull, upperGL_add]

theorem pull_upper_block (g : GL n ℝ) (h : GL m ℝ) :
    (p.upper q C).pull (glBlock g h) =
      (p.pull g).upper (q.pull h) (g⁻¹.val * C * h.val) := by
  rw [upper, upper, pull_pull, upperGL_glBlock, ← pull_pull, pull_block]

theorem mat_upper :
    (p.upper q C).mat = fromBlocks p.mat (p.mat * C) (Cᵀ * p.mat) (Cᵀ * p.mat * C + q.mat) := by
  simp [upper, mat_pull, mat_block, val_upperGL, fromBlocks_transpose, fromBlocks_multiply]

theorem exists_upper : ∃ p q C, E = upper p q C := by
  let C := E.first.gl⁻¹.val * E.mat.toBlocks₁₂
  have e : E.first.mat * C = E.mat.toBlocks₁₂ := by
    unfold C
    rw [← val_gl, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  let F := E.pull (upperGL C)⁻¹
  have off : F.mat.toBlocks₁₂ = 0 := by
    unfold F
    rw [mat_pull, inv_upperGL, val_upperGL]
    conv_lhs => arg 1; lhs; rhs; rw [← E.mat_blocks]
    simp [fromBlocks_transpose, fromBlocks_multiply, e]
  have block_eq : F.first.block F.second = F := by
    apply SPD.ext
    simpa [off, mat_block] using F.mat_blocks
  exact ⟨F.first, F.second, C, by rw [upper, block_eq, inv_pull_cancel]⟩

end OAI.NumberTheory.RankCircuits.SPD
