module

public import OAI.NumberTheory.ShaAV.Seed.Sec
public import OAI.NumberTheory.ShaAV.NN.Basic
public import OAI.NumberTheory.ShaAV.AG.CI.Basic

@[expose] public section
open OAI.NumberTheory.ShaFiniteness Filter Module
namespace SAV.Inner

/-- At almost any fixed prime, a uniform precision-two target for high degree. -/
class MajorityKit [NNData] : Prop where
  often (X : AV) [X.Standard] [X.Algebraic] (hg : 0 < X.g) :
    ∀ᶠ q : Nat.Primes in cofinite, ∃ C : ℕ, 0 < C ∧
      ∀ (K : Amb) [NumberField K], X.Defined K →
      ∀ (e : Pad q) (L : ℕ), C ≤ L →
        ∃ t : Fin X.g → X → ℂ, (∀ i, t i ∈ X.sec 1 L) ∧
          (∀ i, Covariant X.act K (t i)) ∧
          (∀ i x, X.fee 1 L (.fin e) (t i) x ≤ 1) ∧
          ∀ f : Fin X.g → X → ℂ, (∀ i, f i ∈ X.sec 1 L) →
            (∀ i x, X.fee 1 L (.fin e) (f i - t i) x ≤ (q.val : ℝ)⁻¹ ^ 2) →
            ∃ x ∈ zeros f, ∀ (H : Amb) [NumberField H], K ≤ H → X.Rat H x →
              X.e * (L-C)^X.g * finrank ℚ K ≤ finrank ℚ H

end SAV.Inner
