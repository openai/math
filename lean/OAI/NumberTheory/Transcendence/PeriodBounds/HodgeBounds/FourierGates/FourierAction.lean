module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.Growth
public import OAI.NumberTheory.Transcendence.Schanuel.Window.DFT
public import OAI.Analysis.MatrixNorm.BlockDiagonal

/-!
# Fourier amplification of Puiseux matrices

*Arithmetic estimates*, §13, TeX `sec:K5.3`, coefficient and conjugation assertions.

* Variables `true` = s, `false` = root of w. Laurent exponents (the latter
  are **numerators**). We phase the first by all n-th roots, and the second
  by all d-th roots (d the common denominator). For the latter choose a
  primitive d-th root in the coefficient field. Evaluate the matrix at
  each pair and assemble in blocks.
* Apply unitary Fourier on the first index. The matrix, when operating in
  that basis, is by definition conjugated. The conclusion says it is now
  the evaluation of a specific Puiseux matrix, over that same field at the
  original, unrotated arguments. In particular no primitive n-th root in the
  coefficient field is needed.
* Construction, growth, multiplicativity (forwards and inverses then give
  forwards and inverses), absolute convergence, evaluation identity,
  determinant, and effect of changing initial branch and ordering.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates

open Arith OAI.NumberTheory.Transcendence.Schanuel Window VolumeComparison Puiseux Matrix
open scoped Kronecker

namespace Pump

variable {K X Y : Type} [Field K]

abbrev Hub (n d : ℕ) (X : Type) := Fin n × Fin d × X

open scoped Fin.CommRing in
/-- Shift by `j` on modes. -/
def kick (K : Type) [Field K] (n : ℕ) [NeZero n] (j : ℤ) :
    Matrix (Fin n) (Fin n) K :=
  .of fun i k => if i - (j : Fin n) = k then 1 else 0

/-- The branch factor. -/
def flag (ζ : K) (d : ℕ) (j : ℤ) : Matrix (Fin d) (Fin d) K :=
  diagonal fun b => (ζ ^ b.val) ^ j

/-- Phasing both root arguments; the second in the chosen embedding. -/
def read (ω : ℂ) (z : Bool → ℂ) {n d : ℕ} (l : Fin n) (b : Fin d) : Bool → ℂ
  | true => z true * sample l
  | false => z false * ω ^ b.val

variable (ζ : K) (n d : ℕ) [NeZero n]

/-- Puiseux amplification. -/
def pump (M : Matrix X Y (Puiseux Bool K)) : Matrix (Hub n d X) (Hub n d Y) (Puiseux Bool K) :=
  .of fun x y => ⟨fun i =>
      (kick K n (i true) ⊗ₖ (flag ζ d (i false) ⊗ₖ coeffM M i)) x y,
    (M x.2.2 y.2.2).isPWO_support.mono fun i hi h0 =>
      hi (by simp [h0])⟩

variable {n d} in
def branch (p : Equiv.Perm (Fin d)) : Equiv.Perm (Hub n d X) :=
  .prodCongr (.refl _) (.prodCongr p (.refl _))

variable [NeZero d] [Fintype X] [DecidableEq X]

variable {n d} in
/-- The Fourier change on an array of endpoint matrices. -/
def prism (A : Fin n → Fin d → Matrix X X ℂ) : Matrix (Hub n d X) (Hub n d X) ℂ :=
  (dft n ⊗ₖ 1) * OAI.Analysis.MatrixNorm.rowBlockDiagonal (fun l => OAI.Analysis.MatrixNorm.rowBlockDiagonal (A l)) * ((dft n)ᴴ ⊗ₖ 1)

/-- Amplification facts, stated at a fixed (finite) register. -/
structure Cert (K X : Type) [Field K] (ζ : K) (n d : ℕ) [NeZero n] [NeZero d]
    [Fintype X] [DecidableEq X] : Prop where
  coeff (M : Matrix X X (Puiseux Bool K)) (i) :
    coeffM (pump ζ n d M) i =
      kick K n (i true) ⊗ₖ (flag ζ d (i false) ⊗ₖ coeffM M i)
  kick_op (v) (σ : K →+* completedAt v) (j) :
    opNorm v ((kick K n j).map σ) = 1
  flag_op (v) (σ : K →+* completedAt v) (j) :
    opNorm v ((flag ζ d j).map σ) = 1
  pole {m} {M : Matrix X X (Puiseux Bool K)} :
    Pole m M → Pole m (pump ζ n d M)
  guard {e m v σ b h} {M : Matrix X X (Puiseux Bool K)} :
    Guard e m v σ b h M → Guard e m v σ b h (pump ζ n d M)
  bulk {e m v σ b h} {M : Matrix X X (Puiseux Bool K)} :
    Bulk e m v σ b h M → Bulk e m v σ b h (pump ζ n d M)
  one :
    pump ζ n d (1 : Matrix X X (Puiseux Bool K)) = 1
  mul (M N : Matrix X X (Puiseux Bool K)) :
    pump ζ n d (M * N) = pump ζ n d M * pump ζ n d N
  abs {σ : K →+* ℂ} {z} {M : Matrix X X (Puiseux Bool K)} :
    AbsoluteM σ z M →
      AbsoluteM σ z (pump ζ n d M) ∧
      ∀ l : Fin n, ∀ b : Fin d, AbsoluteM σ (read (σ ζ) z l b) M
  eval {σ : K →+* ℂ} {z} {M : Matrix X X (Puiseux Bool K)} :
    AbsoluteM σ z M →
      evalM σ z (pump ζ n d M) = prism (fun l b => evalM σ (read (σ ζ) z l b) M)
  det (A : Fin n → Fin d → Matrix X X ℂ) :
    (prism A).det = ∏ l, ∏ b, (A l b).det
  norm_det (A : Fin n → Fin d → Matrix X X ℂ) :
    (∀ l b, ‖(A l b).det‖ = 1) → ‖(prism A).det‖ = 1
  modulation (i : ℤ) :
    dft n * diagonal (fun l => (sample l : ℂ) ^ i) * (dft n)ᴴ = kick ℂ n i
  allBranches (σ : K →+* ℂ) :
    IsPrimitiveRoot (σ ζ) d ∧
    Function.Injective (fun b : Fin d => (σ ζ) ^ b.val) ∧
    (∀ x : ℂ, x ^ d = 1 ↔ ∃ b : Fin d, (σ ζ) ^ b.val = x)
  reorder (σ : K →+* ℂ) {ω : ℂ} (h : IsPrimitiveRoot ω d) {z z' : Bool → ℂ}
      (hs : z true = z' true) (hw : z false ^ d = z' false ^ d) :
    ∃ p, (∀ l : Fin n, ∀ b : Fin d, read (σ ζ) z l (p b) = read ω z' l b) ∧
      ∀ A : (Bool → ℂ) → Matrix X X ℂ,
        (prism (n := n) (fun l b => A (read (σ ζ) z l b))).submatrix (branch p) (branch p) =
          prism (fun l b => A (read ω z' l b))

end Pump

/-- Fourier amplification (*Arithmetic estimates* §13.3, TeX `sec:K5.3`). -/
def FourierAmplification : Prop :=
  ∀ (K X : Type) [Field K] (ζ : K) (n d : ℕ) [NeZero n] [NeZero d]
    [Fintype X] [DecidableEq X],
    IsPrimitiveRoot ζ d → Pump.Cert K X ζ n d

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
