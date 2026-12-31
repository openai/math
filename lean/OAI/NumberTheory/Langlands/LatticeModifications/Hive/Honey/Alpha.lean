module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hive.Honey.Leak

/-!
# A rational mixing matrix, selectively stiff at a pair of probes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hive.Honey

open Matrix Period

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}

structure Stiff (l : Bool → S.Scope p) (σ : S.Emb)
    (α : GL S.Main ℚ) : Prop where
  split (x : Bool) : Splitter α (l x) σ x
  other : ∃ β : GL S.Main ℚ, α.val + β.val = 1 ∧ Splitter β (l true) σ false
  donor {x a s} (X : (l x).Plate a s) (n : ℤ) :
    lat (castQ ℚ_[p.val] α * X.rung none n) ≤ lat (X.rung none n)
  away {x a s} (X : (l x).Plate a s) (d e : S.Dial)
      (q : ℕ) [Fact q.Prime] (_ : q ≠ p) :
    lat (castQ _ α * (X.mainΛ d).fin q) ≤ lat ((X.mainΛ e).fin q)
  arch (a : S.QuakeShape) (d e : S.Dial) :
    ∃ A : GL S.Main ℝ, ∀ {x s} (X : (l x).Plate a s),
      (X.mainΛ d).trans (X.mainΛ e) α = A

def AlphaLaw : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    (l : Bool → S.Scope p) (σ : S.Emb),
    (∀ x, (l x).theta = 1) →
    (l true).τ.comp σ ≠ (l false).τ.comp σ →
    ∃ α, Stiff l σ α

end OAI.NumberTheory.Langlands.LatticeModifications.Hive.Honey
