module

public import OAI.NumberTheory.Transcendence.Eff.NumberFieldDefs
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.AlgebraicIndependent.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

variable {ι : Type}

/-- Polynomial relations on a tuple of complex numbers. -/
def periodIdeal (K : IntermediateField ℚ ℂ) (x : ι → ℂ) :
    Ideal (MvPolynomial ι K) :=
  RingHom.ker (MvPolynomial.aeval x)

variable [ERep ι]

/-- The task of giving generators of the polynomial relations over K. -/
def oracleK (K : IntermediateField ℚ ℂ) (x : ι → ℂ) : ETask :=
  FIND ps : List (MvPolynomial ι K),
    Ideal.span {p | p ∈ ps} = periodIdeal K x

def PIOracle (x : ι → ℂ) : ETask :=
  oracleK qbar x

/-- Express z in terms of x and constants in qbar. -/
def inPI (x : ι → ℂ) (z : ℂ) : ETask :=
  FIND p : MvPolynomial ι qbar × MvPolynomial ι qbar,
    MvPolynomial.aeval x p.2 ≠ 0 ∧
    z = MvPolynomial.aeval x p.1 / MvPolynomial.aeval x p.2

end OAI.NumberTheory.Transcendence.Effective

namespace OAI.NumberTheory.Transcendence.Effective

/-- Basic operations available given a relation-ideal oracle.
Uniformity over the tuple, variable types etc is important.
-/
class PIAPI : Prop where
  coord : Can (ALL (ι : Type) [Fintype ι] [ERep ι] (x : ι → ℂ),
    finData ι ⟶ₑ INPUT i, inPI x (x i))
  alg : Can (ALL (ι : Type) [Fintype ι] [ERep ι] (x : ι → ℂ),
    finData ι ⟶ₑ INPUT z : qbar, inPI x z)
  add : Can (ALL (ι : Type) [Fintype ι] [ERep ι] (x : ι → ℂ),
    finData ι ⟶ₑ ALL a b : ℂ,
      inPI x a ⟶ₑ inPI x b ⟶ₑ inPI x (a + b))
  neg : Can (ALL (ι : Type) [Fintype ι] [ERep ι] (x : ι → ℂ),
    finData ι ⟶ₑ ALL a : ℂ, inPI x a ⟶ₑ inPI x (-a))
  mul : Can (ALL (ι : Type) [Fintype ι] [ERep ι] (x : ι → ℂ),
    finData ι ⟶ₑ ALL a b : ℂ,
      inPI x a ⟶ₑ inPI x b ⟶ₑ inPI x (a * b))
  inv : Can (ALL (ι : Type) [Fintype ι] [ERep ι] (x : ι → ℂ),
    finData ι ⟶ₑ PIOracle x ⟶ₑ ALL a : ℂ, inPI x a ⟶ₑ inPI x a⁻¹)
  eq : Can (ALL (ι : Type) [Fintype ι] [ERep ι] (x : ι → ℂ),
    finData ι ⟶ₑ PIOracle x ⟶ₑ ALL a b : ℂ,
      inPI x a ⟶ₑ inPI x b ⟶ₑ getE (a = b))
  eval : Can (ALL (ι : Type) [Fintype ι] [ERep ι] (x : ι → ℂ),
    finData ι ⟶ₑ PIOracle x ⟶ₑ ALL (κ : Type) [Fintype κ] [ERep κ] (y : κ → ℂ),
      finData κ ⟶ₑ (INPUT j, inPI x (y j)) ⟶ₑ
      INPUT p : MvPolynomial κ qbar, inPI x (MvPolynomial.aeval y p))
  oracle : Can (ALL (ι : Type) [Fintype ι] [ERep ι] (x : ι → ℂ),
    finData ι ⟶ₑ PIOracle x ⟶ₑ ALL (κ : Type) [Fintype κ] [ERep κ] (y : κ → ℂ),
      finData κ ⟶ₑ (INPUT j, inPI x (y j)) ⟶ₑ
      ALL K : IntermediateField ℚ ℂ, coeffData K ⟶ₑ oracleK K y)
  indep : Can (ALL (ι : Type) [Fintype ι] [ERep ι] (x : ι → ℂ),
    finData ι ⟶ₑ PIOracle x ⟶ₑ ALL (κ : Type) [Fintype κ] [ERep κ] (y : κ → ℂ),
      finData κ ⟶ₑ (INPUT j, inPI x (y j)) ⟶ₑ
      ALL K : IntermediateField ℚ ℂ, coeffData K ⟶ₑ getE (AlgebraicIndependent K y))

end OAI.NumberTheory.Transcendence.Effective
