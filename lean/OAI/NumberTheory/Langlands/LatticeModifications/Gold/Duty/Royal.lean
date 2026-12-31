module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Offer
public import OAI.NumberTheory.Langlands.LatticeModifications.Pane.View

/-!
# Tariffs on masks with measured pressure

Royal fees and a Glow criterion.
-/

@[expose] public section

noncomputable section
open Filter Set Topology
open OAI.NumberTheory.Langlands.LatticeModifications.Pane

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gold.Duty

variable {S A Λ : Type*} [GeneralizedBooleanAlgebra A] [Lattice Λ] [Ranked Λ] [BT Λ]
  {D : Duty S A Λ} {f : S → ℝ} {M : Λ} {L : A → ℝ → ℝ → Λ}
  {μ : A → ℝ} {b : Pane.Law}

structure Royal (D : Duty S A Λ) (f : S → ℝ) (M : Λ) (L : A → ℝ → ℝ → Λ)
    (μ : A → ℝ) (b : Pane.Law) : Prop where
  flat : Flat f
  root : D.pay f = M
  atStep (c : A) {j t} : b.ok j → 0 < j → 0 < t → D.step f c j t = L c j t
  view : Pane.View M L μ b

def Eligible (D : Duty S A Λ) (f : S → ℝ) (μ : A → ℝ) (b : Pane.Law) : Prop :=
  ∃ M L, D.Royal f M L μ b

lemma Royal.eligible (h : D.Royal f M L μ b) : D.Eligible f μ b := ⟨_,_,h⟩

lemma Eligible.flat (h : D.Eligible f μ b) : Flat f := by
  obtain ⟨_,_,p⟩ := h
  exact p.flat

def Growth (D : Duty S A Λ) (f : S → ℝ) (a : ℝ) (b c : A) : Prop :=
  ∀ P, (∀ g : S → ℝ, Flat g → 0 ≤ g → (Funds D f g a b ∨ Funds D f g a c) → D.pay g ≤ P) →
    D.pay 0 ≤ P

structure Glow (D : Duty S A Λ) (Ω : A) (a : ℝ) (μ : A → ℝ) (b : Pane.Law)
    (f : S → ℝ) : Prop where
  nonneg : 0 ≤ f
  eligible : D.Eligible f μ b
  grows (c : A) : c ≤ Ω → ∀ ε > 0, ∃ p ≤ c, ∃ q ≤ Ω \ c,
    μ (Ω \ (p ⊔ q)) ≤ ε ∧ D.Growth f a p q

end OAI.NumberTheory.Langlands.LatticeModifications.Gold.Duty
