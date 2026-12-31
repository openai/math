module

public import OAI.NumberTheory.Langlands.LatticeModifications.SamplingBooth

/-! Sampler with a finite team bounding its locations before slope choice. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open Filter Topology

variable {J D : Type} [Group J] [TopologicalSpace J] [MulAction Jᵐᵒᵖ D]

/-- Finite collections of possible templates and of balls in which to conduct trials. -/
structure PatrolTeam (P : Plaques J D) (X : Type) where
  roots : Finset (PlaqueRoot P)
  feet : Finset X
  depth : ℝ
  pos : 0 < depth
  /-- Unweighted count budget; no calibrated bound required on this. -/
  budget : ℝ

variable {P : Plaques J D} {X : Type}

structure PatrolTeam.Fit (T : PatrolTeam P X) (ball : X → ℝ → Set X)
    (r : ℕ) (j : ℝ) (L : Patrol P X) : Prop where
  roots (i) : L.plaque i ∈ T.roots
  feet (i) : ∀ x ∈ L.trial i, ∃ y ∈ T.feet, x ∈ ball y T.depth
  count : j ^ r * L.total (fun _ => 1) ≤ T.budget

namespace Booth

variable [SMul J X] (B : Booth P X)

def SoldBy (T : PatrolTeam P X) (wt : PlaqueRoot P → ℝ) (r : ℕ) (I ξ ε c d j : ℝ) : Prop :=
  ∃ L : Patrol P X, T.Fit B.ball r j L ∧ j ^ r * L.total wt ≤ (1 + ε) * I ∧ B.Served ξ c d j L

/-- Sellability with a finite team depending on the depths but not the slope j. -/
def OpenForSale (V : ℝ → Prop) (wt : PlaqueRoot P → ℝ) (r : ℕ) (I : ℝ) : Prop :=
  ∀ ξ > 0, ∀ ε > 0, ∀ c₀ : ℝ,
    ∃ c d, c₀ < c ∧ c < d ∧ V c ∧ V d ∧
      ∃ T, ∀ᶠ j in 𝓝[>] (0 : ℝ), B.SoldBy T wt r I ξ ε c d j

variable {B} {V : ℝ → Prop} {T : PatrolTeam P X} {wt} {r : ℕ} {I ξ ε c d j : ℝ}

lemma SoldBy.sold (h : B.SoldBy T wt r I ξ ε c d j) : B.Sold wt r I ξ ε c d j :=
  h.imp fun _ => And.right

lemma OpenForSale.sellable (h : B.OpenForSale V wt r I) : B.Sellable V wt r I := by
  intro ξ hξ ε hε c₀
  obtain ⟨c,d,hc,hcd,vc,vd,T,ev⟩ := h ξ hξ ε hε c₀
  exact ⟨c,d,hc,hcd,vc,vd,ev.mono (fun _ => SoldBy.sold)⟩

end Booth
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
