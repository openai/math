module

public import OAI.NumberTheory.Transcendence.Exponential.RR.SSpec

/-!
# Stronger analytic engine

We can make the instruction depend just on the arithmetic port and the
matrix we're trying to approximate (besides a few obvious parameters).
In particular the choices work simultaneously in all admissible scenes,
with any shift data.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.RR.S

open Matrix MatrixApprox Filter Curves

structure Selector where
  run (σ : qbar →+* ℂ) (K : Subfield qbar)
    (V H : Type) [Fintype V] [DecidableEq V] [Fintype H]
    (F : Port V H qbar) (L : ℕ) (M : Matrix V V ℂ) :
    Gate V L qbar

def Selector.Good (g : Selector) : Prop :=
  ∀ (special : Scene) (γ : πpath special.x special.x),
    ∀ (menu : Set Scene), menu.Finite →
    ∀ (Δ : qbar) (ε : ℝ), 0 < ε →
    ∀ c : ℕ, ∀ᶠ c' : ℕ in atTop, ∀ᶠ P : ℝ in atTop,
    ∀ (R : ℝ), 2 ≤ R →
    ∀ (σ₀ : qbar →+* ℂ) (i : qbar), σ₀ i = Complex.I →
    ∀ (K : Subfield qbar), i ∈ K →
    ∀ {V H : Type} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype H],
      Width V P → Width H P →
    ∀ (F : Port V H qbar), Light K P R c F → Prepared K P R c F.d →
    ∀ (e : Extension P special (F.map σ₀)),
    ∀ L : ℕ, P ≤ L →
    let I := g.run σ₀ K V H F L (e.target γ);
      Instruction K σ₀ (e.target γ) R c' I ∧
      (∀ s ∈ menu, ∀ (σ : qbar →+* ℂ)
          {W U : Type} [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U]
          (C : Coord (W × U) V ℂ), C.Small P → ∀ τ, 0 ≤ τ →
          Comparison P R c s (F.map σ) C τ →
            Sensitive P R c' L (I.map σ) C τ) ∧
      Shiftable menu Δ ε K P R c c' F I

/-- Upgrade of `Engine` with uniform instruction selector. -/
def Smart : Prop := ∃ g : Selector, g.Good

theorem Smart.engine (h : Smart) : Engine := by
  obtain ⟨g,h⟩ := h
  intro s γ menu f Δ ε hε c
  filter_upwards [h s γ menu f Δ ε hε c] with c' hc'
  filter_upwards [hc'] with P hP R hr σ i hi K hk V H _ _ _ _ w v F l p e L hL
  exact ⟨_, hP R hr σ i hi K hk w v F l p e L hL⟩

end OAI.NumberTheory.Transcendence.Exponential.RR.S
