module
public import OAI.NumberTheory.ShaAV.MX.Eval.Packet
public import OAI.NumberTheory.ShaAV.MX.Eval.Pole
public import OAI.NumberTheory.ShaAV.MX.RI.Short


public section

namespace SAV.MX

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter

/-- Build the columns of a right inverse to packet evaluation at the
origin. Keep the coefficients integral outside a fixed finite set `S`
and, everywhere, of log modulus at most

  c * (T^4 + l + 1) * n.

Ensure that evaluating at the target centers gives invertible matrices
modulo every required prime.

Here the base field `F` is fixed, and so are `S` and `c`. The grid,
pole, centers `Z` and primes `P` are dynamic. We ask that residue
cardinalities at these primes exceed the number of centers (expressed
using representatives), and that pole avoidance holds there. -/
class RIKit [NNData] : Prop where
  exists_ri (X : AV) [X.Standard] [X.Algebraic] [NeZero X.g]
      (F : OAI.NumberTheory.ShaFiniteness.Amb) [NumberField F] (hF : X.Defined F) :
    ∃ S : Set Nat.Primes, S.Finite ∧ ∃ c : ℝ, 0 ≤ c ∧
      ∀ (K : OAI.NumberTheory.ShaFiniteness.Amb) [NumberField K] (b : X.ι → ℂ), F ≤ K → Pole X K b →
      ∀ (l : ℕ) (I : Type) [DecidableEq I] [Fintype I] (g : I → X), Function.Injective g →
        (∀ i, (2 ^ l : ℕ) • g i = 0) → (∀ i, X.Rat K (g i)) →
      ∀ (Z : Set X) (P : Set Nat.Primes),
        Z.Finite → (∀ z ∈ Z, X.Rat K z) → P.Finite → (∀ p ∈ P, p ∉ S) →
        (∀ p ∈ P, ∀ e : ℂ ≃+* Cp p,
          ∃ s : Finset ℂ, Z.ncard < s.card ∧
            (∀ x ∈ s, x ∈ K ∧ ‖e x‖ ≤ 1) ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ‖e (x - y)‖ = 1) →
        (∀ p ∈ P, ∀ e : ℂ ≃+* Cp p, ∀ z ∈ Z,
          X.size (.fin e) ((2 ^ l : ℕ) • z) ≤
            (World.fin e).v (b ⬝ᵥ X.coord ((2 ^ l : ℕ) • z))) →
      ∃ m : ℕ, ∀ T : ℕ, 0 < T → ∀ᶠ n : ℕ in atTop,
        ∀ N, T * N ≤ (T-1) * X.e * (m+n) →
          ∃ R : Matrix (Atom X l m n) (I × Taylor.idx X.wt N) ℂ,
            (∀ x y, Short K S (c * (T^4 + l + 1 : ℝ) * n) (R x y)) ∧
            atomEval X b l m n N g 0 * R = 1 ∧
            ∀ z ∈ Z, ∀ p ∈ P, ∀ e : ℂ ≃+* Cp p,
              ‖e (atomEval X b l m n N g z * R).det‖ = 1

end SAV.MX
