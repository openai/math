module

public import Mathlib.Topology.Instances.Matrix
public import OAI.NumberTheory.RankCircuits.SPD.Block
import Mathlib.Topology.Algebra.Group.Units

/-!
# Integer lifts for real frames
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Frames
open SPD Matrix

variable {m n : Type*}

def zv (x : n → ℤ) : n → ℝ := fun i => (x i : ℝ)

@[simp] theorem zv_apply (x : n → ℤ) (i : n) : zv x i = (x i : ℝ) := rfl

@[simp] theorem zv_zero : zv (0 : n → ℤ) = 0 := by ext; simp

@[simp] theorem zv_add (x y : n → ℤ) : zv (x+y) = zv x + zv y := by ext; simp
@[simp] theorem zv_sub (x y : n → ℤ) : zv (x-y) = zv x - zv y := by ext; simp
@[simp] theorem zv_neg (x : n → ℤ) : zv (-x) = -zv x := by ext; simp

@[simp] theorem zv_zsmul (a : ℤ) (x : n → ℤ) :
    zv (a • x) = (a : ℝ) • zv x := by ext; simp

@[simp] theorem zv_nsmul (a : ℕ) (x : n → ℤ) :
    zv (a • x) = (a : ℝ) • zv x := by ext; simp

theorem zv_injective : Function.Injective (zv (n := n)) := by
  intro x y h
  ext i
  simpa using congrFun h i

@[simp] theorem zv_eq_zero (x : n → ℤ) : zv x = 0 ↔ x = 0 :=
  by rw [← zv_zero, zv_injective.eq_iff]

theorem dot_zv [Fintype n] (x y : n → ℤ) : zv x ⬝ᵥ zv y = ((x ⬝ᵥ y : ℤ) : ℝ) := by
  simp [dotProduct]

@[simp] theorem zv_elim (x : n → ℤ) (y : m → ℤ) :
    zv (Sum.elim x y) = Sum.elim (zv x) (zv y) := by ext (_|_) <;> rfl

def zm (A : Matrix n m ℤ) : Matrix n m ℝ := A.map (Int.castRingHom ℝ)

@[simp] theorem zm_apply (A : Matrix n m ℤ) (i : n) (j : m) :
    zm A i j = (A i j : ℝ) := rfl

theorem zm_injective : Function.Injective (zm (n := n) (m := m)) := by
  intro X Y h
  ext i j
  have : (X i j : ℝ) = _ := congr($h i j)
  simpa using this

theorem zm_vecMulVec (x : n → ℤ) (y : m → ℤ) :
    zm (vecMulVec x y) = vecMulVec (zv x) (zv y) := by
  ext; simp [vecMulVec]

theorem zv_mulVec [Fintype m] (A : Matrix n m ℤ) (x : m → ℤ) :
    zv (A *ᵥ x) = zm A *ᵥ zv x := by
  ext; simp [mulVec, dotProduct]

variable [Fintype n] [DecidableEq n]

def zg : GL n ℤ →* GL n ℝ :=
  GeneralLinearGroup.map (Int.castRingHom ℝ)

theorem val_zg (g : GL n ℤ) : (zg g).val = zm g.val := rfl

theorem zg_injective : Function.Injective (zg (n := n)) := by
  intro g h e
  exact Units.ext (zm_injective congr(($e).val))

theorem zg_star (g : GL n ℤ) : zg (star g) = star (zg g) := by
  apply Units.ext
  rw [val_star, val_zg, val_zg, Units.coe_star, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial]
  rfl

theorem det_zg (g : GL n ℤ) : |(zg g).val.det| = 1 := by
  have hx : (zg g).val.det = (g.val.det : ℝ) :=
    (RingHom.map_det (Int.castRingHom ℝ) g.val).symm
  rw [hx]
  exact abs_unit_intCast (GeneralLinearGroup.det g)

variable [Fintype m] [DecidableEq m]

theorem zg_glReindex (e : n ≃ m) (g : GL n ℤ) :
    zg (glReindex e g) = glReindex e (zg g) := Units.ext rfl

theorem zg_glBlock (g : GL n ℤ) (h : GL m ℤ) :
    zg (glBlock g h) = glBlock (zg g) (zg h) := by
  apply Units.ext
  simp [val_zg, val_glBlock, zm, fromBlocks_map]

theorem zg_upperGL (C : Matrix n m ℤ) : zg (upperGL C) = upperGL (zm C) := by
  apply Units.ext
  simp [val_zg, val_upperGL, zm, fromBlocks_map]

theorem zg_lowerGL (C : Matrix m n ℤ) : zg (lowerGL C) = lowerGL (zm C) := by
  apply Units.ext
  simp [val_zg, val_lowerGL, zm, fromBlocks_map]

open Topology

omit [Fintype n] [DecidableEq n] in
theorem closedEmbedding_zv : IsClosedEmbedding (zv (n := n)) :=
  IsClosedEmbedding.piMap (fun _ => Int.isClosedEmbedding_coe_real)

omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] in
theorem closedEmbedding_zm : IsClosedEmbedding (zm (n := n) (m := m)) :=
  IsClosedEmbedding.piMap (fun _ => closedEmbedding_zv)

theorem closedEmbedding_zg : IsClosedEmbedding (zg (n := n)) :=
  IsClosedEmbedding.units_map (α := Matrix n n ℤ) (β := Matrix n n ℝ)
    (f := (Int.castRingHom ℝ).mapMatrix.toMonoidHom)
    closedEmbedding_zm

end OAI.NumberTheory.RankCircuits.Frames
