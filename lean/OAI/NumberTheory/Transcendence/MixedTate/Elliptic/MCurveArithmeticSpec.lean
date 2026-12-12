module

public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.QExpansion


@[expose] public section

open UpperHalfPlane ModularForm CongruenceSubgroup MatrixGroups

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve

/-- Forms of weights two and three on nonidentity roots of unity T at Γ₁ level N.

The slash operation by Γ₀ is given by the lower-right entry acting on T.
Scaling by (1−T)^k yields q-expansion coefficients integral polynomial in T,
for polynomials (depending on k,N) whose values at T=1 are controlled.

We don't specify the form at other T. -/
class TorsionPad : Prop where
  forms (N : ℕ) [NeZero N] (k : ℕ) (hk : k = 2 ∨ k = 3) :
    ∃ (f : ℂ → ModularForm (Gamma1 N) k) (P : ℕ → Polynomial ℤ),
      (∀ n : ℕ, (P n).eval 1 = if n = 0 then (if k = 2 then 12 else 24) else 0) ∧
      ∀ (T : ℂ), T ^ N = 1 → T ≠ 1 →
        (∀ γ : SL(2, ℤ), γ ∈ Gamma0 N →
          (f T : ℍ → ℂ) ∣[(k : ℤ)] γ = (f (T ^ γ.1 1 1) : ℍ → ℂ)) ∧
        (∀ n, Polynomial.aeval T (P n) = (1 - T) ^ k * (qExpansion 1 (f T)).coeff n)

/-- Every complex modular form of full congruence level has coefficients
in a finitely generated ℤ-module. -/
class WeakArithmetic : Prop where
  bounded {N : ℕ} [NeZero N] {k : ℤ} (f : ModularForm (Gamma N) k) :
    ∃ L : Submodule ℤ ℂ, L.FG ∧ ∀ n, (qExpansion N f).coeff n ∈ L

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
