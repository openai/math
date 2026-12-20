module

public import OAI.NumberTheory.ShaAV.Seed.Sec
public import OAI.NumberTheory.ShaAV.Twist.AV

public section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits Module Real

namespace SAV.SeedSmall

class Theory : Prop where
  small_span (X : AV) [X.Standard] [X.Algebraic] (F : Amb) [NumberField F]
      (d : X.Defined F) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n → ∀ (T : Twist (X.auto d)), T.Killed n →
      ∀ (K : Amb) [NumberField K], F ≤ K → T.Defined K 0 →
        Submodule.span ℂ {f | X.SmallSec n 1 T.actAll F
          (C * (1 + log n) + log (finrank ℚ K) + adelicCost K + 1) f} = X.sec n 1

  mixed_local (X : AV) [X.Standard] [X.Algebraic] (F : Amb) [NumberField F]
      (d : X.Defined F) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n → ∀ (T : Twist (X.auto d)), T.Killed n →
      ∀ (p : Nat.Primes) (e : Pad p),
      ∃ (m : Fin 6 → ℕ) (b : Fin 6 → X) (f : (Fin 6 → X.ι) → X → ℂ),
        m 0 = 1 ∧ (∀ j, m j ≤ n) ∧ b 0 = 0 ∧ (∀ j, X.Rat (F ⊔ padQ e) (b j)) ∧
        (∀ i, f i ∈ X.sec n 1) ∧ (∀ i, Covariant T.actAll (F ⊔ padQ e) (f i)) ∧
        (∀ x, ∃ a : ℂ, ∀ i, f i x =
          a * ∏ j, X.coord (m j • (T.ctr e - x) + b j) (i j)) ∧
        (∀ i x, X.fee n 1 (.fin e) (f i) x ≤ 1) ∧
        (∀ x, ∃ i, C⁻¹ ≤ X.fee n 1 (.fin e) (f i) x)

end SAV.SeedSmall
