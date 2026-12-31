module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Team

/-! Strengthen stock with many tolls. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open Filter Topology

variable {J D : Type} [Group J] [TopologicalSpace J] [MulAction Jᵐᵒᵖ D]
  {P : Plaques J D} {X : Type}

abbrev Tolls (P : Plaques J D) :=
  (PlaqueRoot P → ℝ) → ℝ → Prop

namespace Booth

variable [SMul J X] (B : Booth P X)

def Market (T : PatrolTeam P X) (F : Tolls P) (r : ℕ) (ξ ε c d j : ℝ) : Prop :=
  ∃ L : Patrol P X, T.Fit B.ball r j L ∧
    (∀ wt I, F wt I → j ^ r * L.total wt ≤ (1 + ε) * I) ∧
    B.Served ξ c d j L

def Fair (V : ℝ → Prop) (F : Tolls P) (r : ℕ) : Prop :=
  ∀ ξ > 0, ∀ ε > 0, ∀ c₀ : ℝ,
    ∃ c d, c₀ < c ∧ c < d ∧ V c ∧ V d ∧
      ∃ T, ∀ᶠ j in 𝓝[>] (0 : ℝ), B.Market T F r ξ ε c d j

variable {B} {V : ℝ → Prop} {T : PatrolTeam P X} {F : Tolls P}
         {wt} {r : ℕ} {I ξ ε c d j : ℝ}

lemma Market.soldBy (h : B.Market T F r ξ ε c d j) (f : F wt I) :
    B.SoldBy T wt r I ξ ε c d j :=
  h.imp fun _ h => ⟨h.1,h.2.1 _ _ f,h.2.2⟩

lemma Fair.openForSale (h : B.Fair V F r) (f : F wt I) : B.OpenForSale V wt r I := by
  intro ξ hξ ε hε c₀
  obtain ⟨c,d,hc,hcd,vc,vd,T,ev⟩ := h ξ hξ ε hε c₀
  exact ⟨c,d,hc,hcd,vc,vd,T,ev.mono (fun _ h => h.soldBy f)⟩

end Booth
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
