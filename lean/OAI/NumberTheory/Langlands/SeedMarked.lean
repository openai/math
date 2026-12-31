module

public import OAI.NumberTheory.Langlands.SeedEventually

/-! Label seed flags by any extra condition we want to preserve. -/

@[expose] public section
namespace OAI.NumberTheory.Langlands

open InformationTheory.Langlands

abbrev FlagMark (A : Ac) [Abel A] :=
  ∀ {I : Type} [Fintype I] {P : A} {n : ℕ}, NFlag n (Sb (copies I P)) → Prop

variable {A : Ac} [Abel A] [Measured A] [QLinear A]

def SeedMarked (B : ℕ) (mark : FlagMark A) : Prop :=
  ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    ∀ (I : Type) [Fintype I], Fintype.card I = 2 ^ d →
    ∀ b : KraftBook (Matrix I I ℚ),
    ∃ P : A, 0 < len A P ∧
      ∃ (n : ℕ) (F : NFlag n (Sb (copies I P))), mark F ∧
      b.All (fun M k => F.MatLoss M (B * (k + 1))) ∧
        (d : ℝ) ≤ B * F.switchRms ^ 2

theorem SeedEventually.marked {B : ℕ} (h : SeedEventually A B) :
    SeedMarked (A := A) B (fun _ => True) := by
  simpa only [SeedMarked, SeedEventually, true_and] using h

end OAI.NumberTheory.Langlands
