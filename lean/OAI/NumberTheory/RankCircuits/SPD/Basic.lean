module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
open Matrix

@[ext] structure SPD (n : Type*) where
  mat : Matrix n n ℝ
  posDef : mat.PosDef

namespace SPD

variable {n : Type*}

section
variable (p : SPD n)

theorem transpose : p.matᵀ = p.mat := by
  simpa using p.posDef.isHermitian.eq

theorem symm (i j : n) : p.mat i j = p.mat j i := by
  exact congr($p.transpose j i)

end

section
variable [Fintype n] (p : SPD n)

def eval (x : n → ℝ) : ℝ := x ⬝ᵥ p.mat *ᵥ x

theorem eval_pos {x : n → ℝ} (h : x ≠ 0) : 0 < p.eval x := by
  simpa [eval] using p.posDef.dotProduct_mulVec_pos h

theorem eval_nonneg (x : n → ℝ) : 0 ≤ p.eval x := by
  simpa [eval] using p.posDef.posSemidef.dotProduct_mulVec_nonneg x

@[simp] theorem eval_zero : p.eval 0 = 0 := by simp [eval]

@[simp] theorem eval_neg (x : n → ℝ) : p.eval (-x) = p.eval x := by simp [eval, mulVec_neg]

theorem eval_smul (a : ℝ) (x : n → ℝ) : p.eval (a • x) = a ^ 2 * p.eval x := by
  simp [eval, mulVec_smul, dotProduct_smul, smul_dotProduct, sq, mul_assoc]

theorem dot_swap (x y : n → ℝ) : x ⬝ᵥ p.mat *ᵥ y = y ⬝ᵥ p.mat *ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, transpose, dotProduct_comm]

theorem eval_add (x y : n → ℝ) :
    p.eval (x + y) = p.eval x + p.eval y + 2 * (x ⬝ᵥ p.mat *ᵥ y) := by
  simp only [eval, add_dotProduct, dotProduct_add, mulVec_add, dot_swap p y x]
  ring

@[simp] theorem eval_single [DecidableEq n] (i : n) :
    p.eval (Pi.single i 1) = p.mat i i := by simp [eval]

theorem ext_eval {p q : SPD n} (h : ∀ x, p.eval x = q.eval x) : p = q := by
  classical
  ext i j
  have e := h (Pi.single i 1 + Pi.single j 1)
  rw [eval_add, eval_add, h, h] at e
  simpa using e
end

section
variable [DecidableEq n]

instance : One (SPD n) := ⟨1, PosDef.one⟩

instance : Inhabited (SPD n) := ⟨1⟩

@[simp] theorem mat_one : (1 : SPD n).mat = 1 := rfl

@[simp] theorem eval_one [Fintype n] (x : n → ℝ) : (1 : SPD n).eval x = x ⬝ᵥ x := by
  simp [eval]

def diagE (a : n → ℝ) : SPD n :=
  ⟨diagonal (fun i => Real.exp (a i)), PosDef.diagonal fun _ => Real.exp_pos _⟩

theorem mat_diagE (a : n → ℝ) :
    (diagE a).mat = diagonal (fun i => Real.exp (a i)) := rfl

@[simp] theorem diagE_zero : diagE (0 : n → ℝ) = 1 := by
  ext
  simp [mat_diagE, diagonal_apply, Matrix.one_apply]

theorem eval_diagE [Fintype n] (a x : n → ℝ) :
    (diagE a).eval x = ∑ i, Real.exp (a i) * x i ^ 2 := by
  simp only [eval, mat_diagE, dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun _ _ => by ring
end

variable [Fintype n] [DecidableEq n] (p : SPD n)

def gl : GL n ℝ := p.posDef.isUnit.unit

@[simp] theorem val_gl : p.gl.val = p.mat := rfl

theorem gl_injective : Function.Injective (gl (n := n)) := by
  intro p q h
  change p.gl = q.gl at h
  exact SPD.ext (congr(($h).val))

@[simp] theorem star_gl : star p.gl = p.gl :=
  Units.ext p.posDef.isHermitian.eq

@[simp] theorem gl_one : (1 : SPD n).gl = 1 := Units.ext rfl

theorem val_star (g : GL n ℝ) : (star g).val = g.valᵀ :=
  conjTranspose_eq_transpose_of_trivial _

def pull (g : GL n ℝ) : SPD n :=
  ⟨g.valᵀ * p.mat * g.val, by
    rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
    exact (Matrix.IsUnit.posDef_star_left_conjugate_iff g.isUnit).mpr p.posDef⟩

theorem mat_pull (g : GL n ℝ) : (p.pull g).mat = g.valᵀ * p.mat * g.val := rfl

theorem gl_pull (g : GL n ℝ) : (p.pull g).gl = star g * p.gl * g := by
  apply Units.ext
  rw [val_gl, mat_pull, Units.val_mul, Units.val_mul, val_star, val_gl]

theorem eval_pull (g : GL n ℝ) (x : n → ℝ) :
    (p.pull g).eval x = p.eval (g.val *ᵥ x) := by
  rw [eval, eval, mat_pull, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_transpose]

@[simp] theorem pull_one : p.pull 1 = p := by
  apply gl_injective
  simp [gl_pull]

theorem pull_pull (g h : GL n ℝ) : (p.pull g).pull h = p.pull (g * h) := by
  apply gl_injective
  simp [gl_pull, mul_assoc]

@[simp] theorem pull_inv_cancel (g : GL n ℝ) : (p.pull g).pull g⁻¹ = p := by simp [pull_pull]
@[simp] theorem inv_pull_cancel (g : GL n ℝ) : (p.pull g⁻¹).pull g = p := by simp [pull_pull]

instance : Inv (SPD n) := ⟨fun p => ⟨_, p.posDef.inv⟩⟩

theorem mat_inv : p⁻¹.mat = p.mat⁻¹ := rfl

@[simp] theorem gl_inv : p⁻¹.gl = p.gl⁻¹ :=
  Units.ext (GeneralLinearGroup.coe_inv p.gl).symm

instance : InvolutiveInv (SPD n) where
  inv_inv _ := gl_injective (by simp)

theorem inv_pull (g : GL n ℝ) : (p.pull g)⁻¹ = p⁻¹.pull (star g⁻¹) :=
  gl_injective (by simp [gl_pull, star_inv, mul_assoc])

theorem gl_diagE_add (a b : n → ℝ) :
    (diagE (a + b)).gl = (diagE a).gl * (diagE b).gl := by
  apply Units.ext
  simp [mat_diagE, Real.exp_add, diagonal_mul_diagonal]

theorem inv_diagE (a : n → ℝ) : (diagE a)⁻¹ = diagE (-a) :=
  gl_injective (by rw [gl_inv, inv_eq_iff_mul_eq_one, ← gl_diagE_add]; simp)

def flat (g : GL n ℝ) (a : n → ℝ) : SPD n := (diagE a).pull g

@[simp] theorem flat_one (a : n → ℝ) : flat 1 a = diagE a := pull_one _

theorem flat_zero (g : GL n ℝ) : flat g 0 = (1 : SPD n).pull g := by simp [flat]

theorem pull_flat (g h : GL n ℝ) (a : n → ℝ) :
    (flat g a).pull h = flat (g * h) a := pull_pull ..

theorem eval_flat (g : GL n ℝ) (a x : n → ℝ) :
    (flat g a).eval x = ∑ i, Real.exp (a i) * (g.val *ᵥ x) i ^ 2 := by
  rw [flat, eval_pull, eval_diagE]

theorem inv_flat (g : GL n ℝ) (a : n → ℝ) :
    (flat g a)⁻¹ = flat (star g⁻¹) (-a) := by rw [flat, flat, inv_pull, inv_diagE]

/-- Change of frame within a flat, translating log coordinates. -/
theorem flat_shift (g : GL n ℝ) (a b : n → ℝ) :
    flat ((diagE ((1/2 : ℝ) • a)).gl * g) b = flat g (a + b) := by
  rw [← pull_flat, flat, flat]
  congr 1
  apply gl_injective
  rw [gl_pull, star_gl, ← gl_diagE_add, ← gl_diagE_add,
    add_right_comm _ b, ← add_smul]
  norm_num

section Scale
-- no finite assumptions needed on definition

omit [Fintype n] [DecidableEq n]

/-- Scale by an exponential, i.e. translate log coordinates by a constant. -/
def scale (r : ℝ) : SPD n :=
  ⟨Real.exp r • p.mat, p.posDef.smul (Real.exp_pos r)⟩

theorem mat_scale (r : ℝ) : (p.scale r).mat = Real.exp r • p.mat := rfl

@[simp] theorem scale_zero : p.scale 0 = p := SPD.ext (by simp [mat_scale])

theorem scale_add (r s : ℝ) : p.scale (r+s) = (p.scale s).scale r :=
  SPD.ext (by simp [mat_scale, Real.exp_add, mul_smul])

end Scale

omit [DecidableEq n] in
theorem eval_scale (r : ℝ) (x : n → ℝ) :
    (p.scale r).eval x = Real.exp r * p.eval x := by
  simp [eval, mat_scale, smul_mulVec, dotProduct_smul]

theorem pull_scale (r : ℝ) (g : GL n ℝ) :
    (p.scale r).pull g = (p.pull g).scale r :=
  SPD.ext (by simp [mat_scale, mat_pull])

omit [Fintype n] in
theorem scale_diagE (a : n → ℝ) (r : ℝ) :
    (diagE a).scale r = diagE (fun i => r + a i) := by
  apply SPD.ext
  rw [mat_scale, mat_diagE, mat_diagE, ← diagonal_smul]
  simp only [Real.exp_add]; rfl

theorem scale_flat (a : n → ℝ) (g : GL n ℝ) (r : ℝ) :
    (flat g a).scale r = flat g (fun i => r + a i) := by
  rw [flat, flat, ← pull_scale, scale_diagE]

end OAI.NumberTheory.RankCircuits.SPD
