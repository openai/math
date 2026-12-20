module

public import OAI.NumberTheory.ShaAV.MX.RI.WordKit
public import OAI.NumberTheory.ShaAV.MX.Eval.Packet


public section

namespace SAV.MX

open OAI.NumberTheory.RankCircuits EC Filter

/-- A short RI at source center zero, plus local integral RI's at any
centers avoiding the pole, for packet evaluations of atoms on any
injective rational grid killed by `2^l`. Here positive `T` is the
inverse fractional deficit, and `m` a separator cutoff fixed as
the downstairs degree `n` tends to infinity. -/
class GridRIKit [NNData] : Prop where
  exists_ri (X : AV) [X.Standard] [X.Algebraic] [NeZero X.g]
      (F : OAI.NumberTheory.ShaFiniteness.Amb) [NumberField F] (hF : X.Defined F) :
    ∃ S : Set Nat.Primes, S.Finite ∧ ∃ c : ℝ, 0 ≤ c ∧
      ∀ (K : OAI.NumberTheory.ShaFiniteness.Amb) [NumberField K] (b : X.ι → ℂ), F ≤ K → Pole X K b →
      ∀ (l : ℕ) (I : Type) [DecidableEq I] (g : I → X), Function.Injective g →
        (∀ i, (2 ^ l : ℕ) • g i = 0) → (∀ i, X.Rat K (g i)) →
      ∃ m : ℕ, ∀ T : ℕ, 0 < T → ∀ᶠ n : ℕ in atTop,
        ∀ N, T * N ≤ (T-1) * X.e * (m+n) →
          HasRI (Short K S (c * (T^4 + l + 1 : ℝ) * n)) (atomEval X b l m n N g 0) ∧
          ∀ p ∉ S, ∀ (e : ℂ ≃+* Cp p) (x : X),
            X.size (.fin e) ((2 ^ l : ℕ) • x) ≤
              (World.fin e).v (b ⬝ᵥ X.coord ((2 ^ l : ℕ) • x)) →
            HasRI (fun z => (World.fin e).v z ≤ 1) (atomEval X b l m n N g x)

end SAV.MX
