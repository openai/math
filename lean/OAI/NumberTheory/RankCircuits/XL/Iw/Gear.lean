module

public import OAI.NumberTheory.RankCircuits.XL.Iw.Sail
public import OAI.NumberTheory.RankCircuits.XL.Iw.Roller

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)
open Auto

/-- The Iwasawa lemmas used by Patch. -/
class Gear : Prop where
  cool : ∀ {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H] {W : Kq p →* End ℤ_[p] H},
    3 ≤ p.val → Spin W → ∀ x : H, ∃ d, Cool (kPieces W) d x

  roll : ∀ {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
    {W : Kq p →* End ℤ_[p] H} {E : Submodule ℤ_[p] H},
    3 ≤ p.val → Spin W → Holds (kPieces W) E → (∀ x ∈ E, p.val • x = 0) →
    (∃ C : ℕ, ∀ (m : ℕ) (t : Finset H),
      (∀ x ∈ t, x ∈ E ∧ FixedBall W (m+2) x) →
      t.card ≤ p.val ^ (C * p.val ^ m * (m+1)^C)) →
    ∃ b C, Roller (kPieces W) E b C

  amplify : ∀ {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
    {W : Kq p →* End ℤ_[p] H} {ι : Type} [Fintype ι] [DecidableEq ι] {J : ι → End ℤ_[p] H}
    {M : Submodule ℤ_[p] H} {n d : ℕ} {δ : End ℤ_[p] H} {x : H},
    3 ≤ p.val → Spin W → Diamonds W J →
    Holds (gust W J) M → Sail W J n M →
    (∀ i, Commute δ (gust W J i)) →
    x ∈ M → Cool (gust W J) d x → δ x ≠ 0 →
    ∀ t : ℕ, d + (Fintype.card ι + 4)*t ≤ n →
    ∃ s : Finset H, p.val ^ (t ^ (Fintype.card ι + 4)) ≤ s.card ∧
      ∀ y ∈ s, ∃ z ∈ M, Cool (gust W J) (d + (Fintype.card ι + 4)*t) z ∧ δ z = y

end OAI.NumberTheory.RankCircuits.XL.Iw
