module

public import OAI.NumberTheory.Transcendence.Eff.Data
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Tasks: algebra

Finite sums (including polynomials via monoid algebras) represented by
_not necessarily reduced_ lists of terms.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

universe u v
variable {R : Type u} {ι : Type v}

def sparseSum [AddCommMonoid R] (l : List (ι × R)) : ι →₀ R :=
  (l.map fun p => Finsupp.single p.1 p.2).sum

instance repFinsupp [ERep ι] [ERep R] [AddCommMonoid R] : ERep (ι →₀ R) :=
  .image sparseSum

instance repMonoidAlgebra [ERep ι] [ERep R] [Semiring R] :
    ERep (MonoidAlgebra R ι) :=
  .via MonoidAlgebra.coeff

instance repAddMonoidAlgebra [ERep ι] [ERep R] [Semiring R] :
    ERep (AddMonoidAlgebra R ι) :=
  .via AddMonoidAlgebra.coeff

instance repPolynomial [ERep R] [Semiring R] : ERep (Polynomial R) :=
  .via Polynomial.toFinsupp

example [ERep ι] [ERep R] [CommSemiring R] : ERep (MvPolynomial ι R) :=
  inferInstance

variable (S : Type u) [ERep S]

def addOps [Zero S] [Add S] : ETask :=
  getE (0 : S) ∧ₑ getE (fun x y : S => x + y)

def mulOps [One S] [Mul S] : ETask :=
  getE (1 : S) ∧ₑ getE (fun x y : S => x * y)

def semiringOps [Zero S] [One S] [Add S] [Mul S] : ETask :=
  addOps S ∧ₑ mulOps S

def ringOps [Zero S] [One S] [Add S] [Mul S] [Neg S] : ETask :=
  semiringOps S ∧ₑ getE (fun x : S => -x)

/-- Enumerable ring with semidecidable equality. -/
def enumRing [Ring S] : ETask :=
  ringOps S ∧ₑ semiEqE S ∧ₑ enumerate S

def fieldOps [Zero S] [One S] [Add S] [Mul S] [Neg S] [Inv S] : ETask :=
  ringOps S ∧ₑ getE (fun x : S => x⁻¹)

/-- Enumerable division ring with decidable equality. -/
def enumField [DivisionRing S] : ETask :=
  fieldOps S ∧ₑ decEqE S ∧ₑ enumerate S

end OAI.NumberTheory.Transcendence.Effective
