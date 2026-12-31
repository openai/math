module

public import OAI.Analysis.Langlands.Frobenius
public import Mathlib.Algebra.Star.Subalgebra
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Data.Matrix.Composition

/-!
# Block matrix volumes: definitions

Part of P2, §§centering–spread. Also needed earlier in P6.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume

open Matrix
open scoped Analysis.Langlands.Frobenius

namespace BlockNorm

variable {i j p q : Type*} [Fintype i] [Fintype j] [Fintype p] [Fintype q]

/-- Use along with `OAI.Analysis.Langlands.Frobenius`. -/
scoped instance normedAddCommGroup : NormedAddCommGroup (Matrix i j (Matrix p q ℂ)) where
  __ := Matrix.frobeniusNormedAddCommGroup
  toUniformSpace :=
    { (Matrix.frobeniusNormedAddCommGroup :
          NormedAddCommGroup (Matrix i j (Matrix p q ℂ))).toMetricSpace.toUniformSpace with
      toTopologicalSpace := inferInstance }

scoped instance normedSpace : NormedSpace ℝ (Matrix i j (Matrix p q ℂ)) :=
  Matrix.frobeniusNormedSpace

end BlockNorm

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

abbrev Rect (n : ℕ) (ι κ : Type) := Matrix ι κ (Mat n)
abbrev Sq (n : ℕ) (ι : Type) := Rect n ι ι

variable {n : ℕ} {ι κ : Type}

/-- Normalized real trace. -/
def theta (B : Mat n) : ℝ := B.trace.re / n

/-- Flatten blocks. -/
abbrev flat : Rect n ι κ ≃ Matrix (ι × Fin n) (κ × Fin n) ℂ :=
  Matrix.comp _ _ _ _ _

def Herm (A : StarSubalgebra ℝ (Mat n)) (D : Sq n ι) : Prop :=
  D.IsHermitian ∧ ∀ i j, D i j ∈ A

def width (a : ℝ) (D : Sq n ι) (i : ι) := a * theta (D i i)

def diagVal (a t : ℝ) : Mat n := (t/a) • 1

open Classical in
/-- Increase effective width. -/
def bump (a : ℝ) (D : Sq n ι) (i : ι) (s : ℝ) : Sq n ι :=
  D + single i i (diagVal a s)

/-- Volume ignores traceless changes on diagonal blocks. -/
def Same (D E : Sq n ι) : Prop :=
  (∀ i, theta (D i i) = theta (E i i)) ∧ (∀ i j, i ≠ j → D i j = E i j)

def attach (D : Sq n ι) (B : Rect n ι κ) (C : Sq n κ) : Sq n (ι ⊕ κ) :=
  fromBlocks D B Bᴴ C

/-- Add probe vertex. -/
def augment (a : ℝ) (D : Sq n ι) (x : ι → Mat n) (t : ℝ) : Sq n (ι ⊕ Unit) :=
  attach D (of fun i _ => x i) (of fun _ _ => diagVal a t)

def sqr (x : ι → Mat n) : Sq n ι :=
  of fun i j => x i * star (x j)

/-- Exponential bound. -/
def envelope (a : ℝ) [Fintype ι] (D : Sq n ι) :=
  Real.exp (∑ i, (width a D i - 1))

/-- Volume as a function of block Hermitian cut parameters.
Values at infinite sizes and outside `Herm` unused. -/
structure Volume (n : ℕ) where
  v : {ι : Type} → Sq n ι → ℝ

def Volume.loss (V : Volume n) (a : ℝ) (D : Sq n ι) (x : ι → Mat n) (t : ℝ) :=
  t * V.v D - V.v (augment a D x t)

def Volume.delta (V : Volume n) (a : ℝ) (D : Sq n ι) (i : ι) (s : ℝ) :=
  V.v (bump a D i s) - V.v D

end OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume
