module

public import OAI.NumberTheory.Langlands.FlagSeparation

/-! # Seed with an unspecified dimension threshold -/

@[expose] public section
namespace OAI.NumberTheory.Langlands

open InformationTheory.Langlands

def SeedEventually (A : Ac) [Abel A] [Measured A] [QLinear A] (B : ℕ) : Prop :=
  ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    ∀ (I : Type) [Fintype I], Fintype.card I = 2 ^ d →
    ∀ b : KraftBook (Matrix I I ℚ),
    ∃ P : A, 0 < len A P ∧
      ∃ (n : ℕ) (F : NFlag n (Sb (copies I P))),
      b.All (fun M k => F.MatLoss M (B * (k + 1))) ∧
        (d : ℝ) ≤ B * F.switchRms ^ 2

theorem SeedAt.seedEventually {A : Ac} [Abel A] [Measured A] [QLinear A]
    {B : ℕ} (s : SeedAt A B) : SeedEventually A B :=
  ⟨B, s⟩

end OAI.NumberTheory.Langlands
