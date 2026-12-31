module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Buffet.Listen

/-!
# Through the furnace

ERA heat consumption. This is requested for pricing, and so needed
only on one player; the partner will be needed for safety.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Buffet
open Wall Ordnance Filter Topology

variable {R : Roster} {S : Shape R} {A : Ordnance S}
  (b : Buffet)
  {Z C E M : Type*} [TopologicalSpace Z]
  [Lattice C] [Ranked C] [Lowers C] [OrderBot C]
  [Lattice E] [Ranked E] [Lowers E] [OrderBot E]
  [Lattice M] [Ranked M] [Lowers M]

structure Priced {J : Type*} (F : Surface Z M) (G : Surface Z E)
    (snow : ℝ → Set Z) (ρ : ℝ) (r : Roast Z (Option J)) : Prop where
  pays (j) : r.Earns F G (some j) b.δ (b.ask ρ) (b.ceiling ρ)
  cold : r.region none ⊆ snow (b.room ρ)

def Fired (p : Pantry A) (T : p.I → ℝ) (m : p.V → ℝ) (U : p.r.Labels)
    (F : Surface Z C) (G : Surface Z E) (dat : Surface Z M)
    (abroad : Set Z) (snow : ℝ → Set Z) (harvest : ℝ) : Prop :=
  ∀ᶠ u in 𝓝[>] 0, Till.Cash u →
    ∀ᶠ Y in atTop, ∀ e : p.X.Arrow Y, ∃ D fee,
      D ⊆ abroad ∧ b.Warranty p F G D harvest u e fee ∧
      ∀ P, b.Chant p T m U u e P →
        ∀ loss, b.Nourished F G harvest loss (A.depth*u) (P.roast D fee) →
          b.Priced dat G snow (A.depth*u) (P.roast D fee)

end OAI.NumberTheory.Langlands.LatticeModifications.Point.Buffet
