module

public import OAI.NumberTheory.Langlands.Score.Score
public import Mathlib.Data.EReal.Basic

/-!
# Score levels including the endpoints
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Score

variable {L : Type*} [CompleteLattice L] (F : Score L)

/-- Upper level at an extended-real threshold. -/
def geE : EReal → L
  | ⊥ => ⊤
  | ⊤ => ⊥
  | (t : ℝ) => F.ge t

@[simp] theorem geE_bot : F.geE ⊥ = ⊤ := rfl
@[simp] theorem geE_top : F.geE ⊤ = ⊥ := rfl
@[simp] theorem geE_coe (t : ℝ) : F.geE (t : EReal) = F.ge t := rfl

theorem geE_antitone : Antitone F.geE := by
  intro s t h
  induction s <;> induction t <;> simp at *
  exact F.ge_antitone h

end OAI.NumberTheory.Langlands.Score
