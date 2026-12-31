module

public import OAI.NumberTheory.Langlands.FlagSeparation

/-! # Bounded-width version of the seed -/

@[expose] public section
namespace OAI.NumberTheory.Langlands

open InformationTheory.Langlands

/-- Strengthens `SeedAt` by bounding width. -/
def SeedBounded (A : Ac) [Abel A] [Measured A] [QLinear A] (B : ℕ) : Prop :=
  ∀ d : ℕ, B ≤ d →
    ∀ (I : Type) [Fintype I], Fintype.card I = 2 ^ d →
    ∀ b : KraftBook (Matrix I I ℚ),
    ∃ P : A, 0 < len A P ∧
      ∃ (n : ℕ) (F : NFlag n (Sb (copies I P))),
        n^2 ≤ B*d ∧
        b.All (fun M k => F.MatLoss M (B * (k + 1))) ∧
        (d : ℝ) ≤ B * F.switchRms ^ 2

theorem SeedBounded.seedAt {A : Ac} [Abel A] [Measured A] [QLinear A] {B : ℕ}
    (h : SeedBounded A B) : SeedAt A B := by
  intro d hd I _ hi b
  obtain ⟨P,hp,n,F,-,rest⟩ := h d hd I hi b
  exact ⟨P,hp,n,F,rest⟩

end OAI.NumberTheory.Langlands
