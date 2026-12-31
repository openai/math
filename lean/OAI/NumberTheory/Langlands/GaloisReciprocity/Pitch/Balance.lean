module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Mesh
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Shot
public import OAI.NumberTheory.Langlands.PNT.Primes

/-!
# Prime contacts between low and high panels

PNT balance in the geometry used by pulse projection.
-/

@[expose] public section

noncomputable section

open Filter

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

/-- Near product contacts and weighted mean. -/
structure Balance {K : Sky} (L H : Shape K) (T : Finset Nat.Primes)
    (w : Nat.Primes → ℝ) (d ε : ℝ) : Prop where
  low (X : Shape K) : X.Starts L → X.side = .low →
    |(∑ p ∈ T, K.contact p 1 X.thick H.thick) - X.mass * H.mass| ≤ ε * (X.mass * H.mass)
  high (Y : Shape K) : Y.Starts H → Y.side = .high →
    |(∑ p ∈ T, K.contact p 1 L.thick Y.thick) - L.mass * Y.mass| ≤ ε * (L.mass * Y.mass)
  weight :
    |(∑ p ∈ T, w p * K.contact p 1 L.thick H.thick) - d * (L.mass * H.mass)| ≤
      ε * (L.mass * H.mass)

/-- Eventually-scale balance. -/
class PrimeBalance : Prop where
  balance (S : Set Nat.Primes) (w : Nat.Primes → ℝ) (d : ℝ) :
    S ∈ cofinite → PNT.HasPNT PNT.primes w d → (∀ p ∈ S, |w p| ≤ 1) →
    ∃ M : ℝ, ∀ s : Scale, M ≤ s.M → ∀ (K : Sky) (L H : Box), s.Low L → s.High H →
      ∃ T : Finset Nat.Primes, ↑T ⊆ S ∧
        Balance (box K .low L) (box K .high H) T w d (Real.sqrt s.d)
  supply (S : Set Nat.Primes) :
    S ∈ cofinite →
    ∃ M : ℝ, ∀ s : Scale, M ≤ s.M → ∀ P : ℝ, P = s.Plo ∨ P = s.Phi →
      ∃ T : Finset Nat.Primes, (∀ p ∈ T, p ∈ S ∧ P ≤ p.val ∧ (p.val : ℝ) ≤ 2 * P) ∧
        P ≤ T.card * s.M ^ 76

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
