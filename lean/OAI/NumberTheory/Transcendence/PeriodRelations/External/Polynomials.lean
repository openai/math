module

public import OAI.NumberTheory.Transcendence.PeriodRelations.External.Basic
public import Mathlib.Algebra.MvPolynomial.Basic

/-!
# External polynomial encodings

Using unary exponents (also in sparse outputs; thus bounds on output
size imply polynomial bounds on degrees themselves).
Terms tagged with their exponents and in arbitrary order.

“Dense” input format here permits any list of terms covering the
support; in particular, literal dense coefficients (indexed by a box
or total degree) for finite variable sets. I.e. the algorithm will work
also on sparser encodings of this kind. No duplicate entries.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.External
open Polytime

variable {σ R : Type*}

/-- Encode an exponent vector by (variable, unary exponent) pairs for
the support. -/
def expo (var : σ → Token) (μ : σ →₀ ℕ) : Token :=
  bag (fun i => var i ⊞ₜ unary (μ i)) μ.support

variable [CommSemiring R]

/-- Sparse coefficients (exactly nonzero ones). -/
def sparse (var : σ → Token) (coeff : R → Token)
    (p : MvPolynomial σ R) : Token :=
  bag (fun μ => expo var μ ⊞ₜ coeff (p.coeff μ)) p.support

/-- Input coefficients (any list covering the support). -/
def dense (var : σ → Token) (coeff : R → Token)
    (p : MvPolynomial σ R) : Token :=
  GIVE s : Finset (σ →₀ ℕ),
    requiring (p.support ⊆ s) (bag (fun μ => expo var μ ⊞ₜ coeff (p.coeff μ)) s)

end OAI.NumberTheory.Transcendence.PeriodRelations.External
