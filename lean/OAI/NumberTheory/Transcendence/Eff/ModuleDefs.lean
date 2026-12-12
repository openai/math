module

public import OAI.NumberTheory.Transcendence.Eff.AlgDefs
public import Mathlib.LinearAlgebra.Basis.Defs

/-! # Effective modules

* `moduleOps` concerns operations on the module; not the scalars.
* `basisData` produces a finite basis with both the vectors and the
  coordinate decomposition map effective.
* `vectorData` for vector spaces: both of these, plus deciding equality.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Effective

open Module

noncomputable section

universe u v w

instance repAddHom {M : Type u} {N : Type v} [AddZeroClass M] [AddZeroClass N]
    [ERep M] [ERep N] : ERep (M →+ N) :=
  .via fun f => ⇑f

instance repAddEquiv {M : Type u} {N : Type v} [Add M] [Add N] [ERep M] [ERep N] :
    ERep (M ≃+ N) :=
  .via fun f => (⇑f, ⇑f.symm)

def addGroupOps (M : Type u) [Zero M] [Add M] [Neg M] [ERep M] : ETask :=
  addOps M ∧ₑ getE (fun x : M => -x)

def smulOps (R : Type u) (M : Type v) [SMul R M] [ERep R] [ERep M] : ETask :=
  getE (fun (r : R) (x : M) => r • x)

def moduleOps (R : Type u) (M : Type v) [Zero M] [Add M] [Neg M] [SMul R M]
    [ERep R] [ERep M] : ETask :=
  addGroupOps M ∧ₑ smulOps R M

section

variable {R S M N : Type*} [Semiring R] [Semiring S]
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module S N] [ERep M] [ERep N]
    (σ : R →+* S) {τ : S →+* R}

instance repLinearMap : ERep (M →ₛₗ[σ] N) :=
  .via fun f => ⇑f

instance repLinearEquiv [RingHomInvPair σ τ] [RingHomInvPair τ σ] :
    ERep (LinearEquiv (σ' := τ) σ M N) :=
  .via fun f => (⇑f, ⇑f.symm)

end

instance repBasis {ι : Type u} {R : Type v} {M : Type w}
    [Semiring R] [AddCommMonoid M] [Module R M] [ERep ι] [ERep R] [ERep M] :
    ERep (Basis ι R M) :=
  .via fun b => (⇑b, ⇑b.repr)

/-- Produce an effective basis indexed by `Fin n`, including n. -/
def basisData (R : Type u) (M : Type v) [Semiring R] [AddCommMonoid M] [Module R M]
    [ERep R] [ERep M] : ETask :=
  SOME p : (Σ n : ℕ, Basis (Fin n) R M), getE p

/-- Task for a finite-dimensional vector space. -/
def vectorData (R : Type u) (M : Type v) [Ring R] [AddCommGroup M] [Module R M]
    [ERep R] [ERep M] : ETask :=
  moduleOps R M ∧ₑ decEqE M ∧ₑ basisData R M

end
end OAI.NumberTheory.Transcendence.Effective
