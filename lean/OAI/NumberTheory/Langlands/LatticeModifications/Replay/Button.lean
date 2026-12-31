module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Listen

/-! # Circuit with two inputs -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open scoped Ac

variable {D : Ac.{0}} [Tensor D] [Abel D] [Measured D]
variable {X B : D} {K J : Type}


abbrev Quiz (T : D) := (U : D) → Mor U T → Mor U T → ℝ

structure Button (X : D) (M : Layout B) where
  K : Type
  [fin : Fintype K]
  line : K → Bool
  c : Circuit M (fun _ : K => X)

attribute [instance] Button.fin

def chord {α : Type} (x y : α) : Bool → α
  | false => x
  | true => y

namespace Button

variable {M : Layout B} (a : Button X M)

def input {U} (x y : Mor U (X ⊗ₒ B)) : Beats B (fun _ : a.K => X) U :=
  fun i => chord x y (a.line i)

structure Fits (f : Quiz (X ⊗ₒ B)) (p ε : ℝ) : Prop where
  tgt : len D a.c.Y ≤ p
  size : (∑ i, len D (a.c.Z i)) ≤ p
  sound (U x y z) : f U x y ≤ a.c.loss (a.input x y) z + ε
  complete (U x y) : ∃ z, a.c.loss (a.input x y) z ≤ f U x y + ε

end Button

def Clicks (M : Layout B) (f : Quiz (X ⊗ₒ B)) (p ε : ℝ) : Prop :=
  ∃ a : Button X M, a.Fits f p ε


lemma Circuit.Heard.clicks [Fintype K] {M : Layout B}
    {f : Test B (fun _ : K => X)} {p ε}
    (h : Circuit.Heard M f p ε) (line : K → Bool) :
    Clicks M (fun U x y => f U (fun i => chord x y (line i))) p ε := by
  obtain ⟨c,t,s,u,l⟩ := h
  exact ⟨⟨K,line,c⟩,t,s,fun _ _ _ => u _ _, fun _ _ _ => l _ _⟩

section correct

variable {E : Ac.{0}} [Abel E] [Measured E]

/-- Small-loss completeness and soundness across tests. -/
structure RightOn {T : E} (P : Sb (bip T T)) (f : J → Quiz T) (ε δ : ℝ) : Prop where
  true_case {U} (x y) : (bip.lift x y).range ≤ P → ∀ j, f j U x y ≤ δ
  false_case {U} (x y) : (∀ j, f j U x y ≤ ε) →
    (len E).rk (bip.lift x y ≫ₐ P.proj) ≤ δ

end correct

def Sounds (M : J → Layout B) (P : Sb (bip (X ⊗ₒ B) (X ⊗ₒ B))) (p ε δ : ℝ) : Prop :=
  ∃ f, RightOn P f ε δ ∧ ∀ j, Clicks (M j) (f j) p ε

end OAI.NumberTheory.Langlands.LatticeModifications.Replay
