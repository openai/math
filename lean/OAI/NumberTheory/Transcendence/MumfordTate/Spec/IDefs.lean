module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.Branch
public import Mathlib.Algebra.MvPolynomial.Eval

/-! # A weak-CDK genericity assertion
Interface for the specialization argument.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec

open Curves Matrix

namespace Patch

variable {r : ℕ}

abbrev baseOpen (f : MvPolynomial (Fin r) ℂ) : Set (Fin r → ℂ) :=
  {x | f.eval x ≠ 0}

/-- Data of a weight zero polarized integral variation. -/
structure Obs {U : Set (Fin r → ℂ)} (a : U) (n : Type) [DecidableEq n] [Fintype n] where
  B : Pairing n
  rat : B.IsRat
  F : (x : U) → πpath a x → Filtration n
  pure (x γ) : B.Pure (F x γ)
  horiz : Branchwise F H.VHS.Horizontal
  mon : πpath a a → GL n ℂ
  compose (δ δ') : mon (δ.trans δ') = mon δ' * mon δ
  integral (δ i j) : ∃ k : ℤ, ↑k = (mon δ).val i j
  isometry (δ) : (mon δ).valᵀ * B.Q * (mon δ).val = B.Q
  equiv (δ : πpath a a) (x : U) (γ : πpath a x) (p : ℤ) (v : n → ℂ) :
    v ∈ F x (δ.trans γ) p ↔ (mon δ).val *ᵥ v ∈ F x γ p

variable {U : Set (Fin r → ℂ)} {a : U} {n : Type} [DecidableEq n] [Fintype n]

def Obs.Persistent (X : Obs a n) (v : n → ℂ) : Prop :=
  ∀ x γ, v ∈ X.F x γ 0

end Patch

open Patch

/-- Outside countably many algebraic hypersurfaces all rational Hodge vectors persist. -/
def GlobalCDK : Prop :=
  ∀ {r : ℕ} (f : MvPolynomial (Fin r) ℂ) {a : baseOpen f}
    {n : Type} [DecidableEq n] [Fintype n] (X : Obs a n),
    ∃ p : ℕ → MvPolynomial (Fin r) ℂ, (∀ i, p i ≠ 0) ∧
      ∀ x : baseOpen f, (∀ i, (p i).eval x.val ≠ 0) →
        ∀ γ (v : n → ℂ), (∀ j, ∃ q : ℚ, ↑q = v j) →
          v ∈ X.F x γ 0 → X.Persistent v

end OAI.NumberTheory.Transcendence.MumfordTate.Spec
