module

public import OAI.NumberTheory.ShaAV.MX.RI.WordKit
public import OAI.NumberTheory.ShaAV.Inf.Group

/-!
# Translated packet right inverses at good places

Variant of origin interpolation for use locally at good primes.
Works for all translated centers with denominator a unit in the projective
norm, giving a right inverse over the valuation ring. Here the key uniformity
is of the good primes in degree, center and denominator; there is also an
absolute degree loss (`X.jetSlack + 2`).
-/

public section
namespace SAV.MX

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter

class WordLocalKit [NNData] : Prop where
  translated (X : AV) [X.Standard] [X.Algebraic] :
    ∀ᶠ p : Nat.Primes in cofinite,
      ∀ (e : ℂ ≃+* Cp p) (b : X.ι → ℂ) (z : X),
      (∀ i, (World.fin e).v (b i) ≤ 1) →
      X.size (.fin e) z ≤ (World.fin e).v (b ⬝ᵥ X.coord z) →
      ∀ n N : ℕ,
        let W := wordEval X b (X.lift z + X.param.arc 0) n N
        (∀ i j, (World.fin e).v (W i j) ≤ 1) ∧
          (N + (X.jetSlack + 2) * X.e ≤ n * X.e →
            HasRI (fun x ↦ (World.fin e).v x ≤ 1) W)

end SAV.MX
