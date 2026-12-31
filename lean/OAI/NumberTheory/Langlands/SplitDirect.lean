module

public import OAI.NumberTheory.Langlands.SignFlip
public import OAI.NumberTheory.Langlands.BiproductWidth
import OAI.NumberTheory.Langlands.SignSplit

/-!
# Sign splitting as direct sum
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace bipro

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] [QLinear C]
  {S : Type*} [Finite S] {X : S → C} (F : Score (Sb (bipro X)))

theorem direct_of_signFlip (hinv : ∀ h, (signFlip X h).score F = F)
    (o : LinearOrder S) :
    Score.direct (F.head o) = F := by
  apply Score.ext
  funext t
  simp only [Score.ge_direct, Score.ge_head]
  have h := prodPi_pull_of_signFlip (fun h => (score_signFlip_iff F h).mp (hinv h) t)
  rw [← h]
  simp only [Sb.head_prodPi]

theorem exists_split_direct {δ : ℝ} (H : Set (S → Bool)) (hd : 0 ≤ δ) (hf : F.L2)
    (hxor : ∀ g ∈ H, ∀ h ∈ H, (fun s => xor (g s) (h s)) ∈ H)
    (hnear : ∀ g ∈ H, F.nd2 ((signFlip X g).score F) ≤ δ)
    (hsep : ∀ s t, (∀ g ∈ H, g s = g t) → s = t) :
    ∃ G : Score (Sb (bipro X)), G.L2 ∧ F.nd2 G ≤ δ ∧
      ∀ o, Score.direct (G.head o) = G := by
  obtain ⟨G,l,d,i⟩ := exists_split F H hd hf hxor hnear
  exact ⟨G,l,d,direct_of_signFlip _ (fun h => i h fun s t e => congrArg h (hsep s t e))⟩

end OAI.NumberTheory.Langlands.bipro
