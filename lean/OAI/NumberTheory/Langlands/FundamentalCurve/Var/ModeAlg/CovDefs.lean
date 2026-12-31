module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.MatrixDefs

/-!
# Covariance and pool definitions
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg

open Matrix
open scoped Analysis.Langlands.Frobenius BlockNorm

variable (M : ModeAlg) {ι κ τ : Type}

/-- Identity (avoids decidable equality parameters). -/
def eye (ι : Type) : M.Sq ι := open Classical in 1

/-- Base block with anchor and hidden rows. -/
def baseMatrix (q : M.Rect ι κ) : M.Sq (ι ⊕ κ) :=
  M.attach (M.eye _) q (M.eye _)

def BasePD (q : M.Rect ι κ) : Prop := M.PD (M.baseMatrix q)

/-- Independence of columns modulo the displayed coordinate vectors.
Intended when `e` is injective. -/
def Independent [Fintype ι] (e : τ → ι) (q : M.Rect ι κ) : Prop :=
  ∃ R : M.Rect κ ι, R * q = M.eye _ ∧ R * M.entry e = 0

variable [Fintype ι]

/-- Residual of fresh coordinates. -/
def resp (X : M.Sq ι) (q : M.Rect ι κ) : M.Sq κ :=
  M.eye _ - qᴴ * X * q

variable [Fintype κ]

/-- Inverse of the new covariance. -/
def precision (X : M.Sq ι) (q : M.Rect ι κ) : M.Sq ι :=
  M.inv X - q * qᴴ

/-- Install spread pins in a covariance matrix. -/
def install (X : M.Sq ι) (q : M.Rect ι κ) : M.Sq ι :=
  X + (X*q) * M.inv (M.resp X q) * (X*q)ᴴ

/-- Reverse an installation. -/
def undo (X : M.Sq ι) (q : M.Rect ι κ) : M.Sq ι :=
  M.inv (M.inv X + q*qᴴ)

/-- Result of installing over the identity; upper left block of
`M.inv (M.baseMatrix q)`. -/
def fullCov (q : M.Rect ι κ) : M.Sq ι :=
  M.inv (M.eye _ - q*qᴴ)

/-- Strictly above the floor for permanent pins. -/
def Margin (X : M.Sq ι) (q : M.Rect ι κ) : Prop :=
  M.BasePD q ∧ M.PD (X - M.fullCov q)

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg

/-!
## A reservoir of covariance extensions
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg

open Matrix
open scoped Analysis.Langlands.Frobenius BlockNorm

variable (M : ModeAlg) {ι κ τ : Type}

def pins (e : κ → ι) : M.Rect ι κ := (1/2 : ℝ) • M.entry e

/-- Covariance floor. Weight 4/3 at permanent coordinates, 1 elsewhere. -/
def floor (p : ι → Bool) : M.Sq ι :=
  of fun i j => if p i then (4/3 : ℝ) • M.eye ι i j else M.eye ι i j

/-- Strictly above the covariance floor. -/
def Above (X : M.Sq ι) (p : ι → Bool) : Prop := M.PD (X - M.floor p)

/-- Pool of addresses for anchors. Satisfies finite extension with arbitrary
new covariance entries (subject to the margin), new permanences, and new
values of an auxiliary field. -/
structure Pool (α : Type) where
  Addr : Type
  perm : Addr → Bool
  v : Addr → α
  X : M.Sq Addr
  above {ι : Type} [Fintype ι] (l : ι ↪ Addr) : M.Above (X.submatrix l l) (perm ∘ l)
  extend {ι κ : Type} [Fintype ι] [Fintype κ]
      (e : ι ↪ κ) (l : ι ↪ Addr) (p : κ → Bool) (w : κ → α) (Y : M.Sq κ)
      (h : M.Above Y p) (hp : ∀ i, p (e i) = perm (l i)) (hw : ∀ i, w (e i) = v (l i))
      (hy : Y.submatrix e e = X.submatrix l l) :
    ∃ k : κ ↪ Addr, (∀ i, k (e i) = l i) ∧ (∀ j, perm (k j) = p j) ∧
      (∀ j, v (k j) = w j) ∧ X.submatrix k k = Y

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg
