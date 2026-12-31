module

public import OAI.NumberTheory.Langlands.LatticeModifications.Orbits.Statement
public import OAI.NumberTheory.Langlands.AG.Higher.Target

/-!
# Support theorem

P4, `supp:basic`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Support
open _root_.CategoryTheory AG Higher Space

open Gr uAtlas Orbits

/-- Support on the basic locus, with associated orbit results at the same
levels to be explicit about the "sufficiently large" and "basic". -/
structure SupportTheorem (p : ℕ) [Fact p.Prime] : Prop where
  support {n : ℕ} {E : Type} [Fintype E] (σ : Equiv.Perm E) (w : List (Step n E)) :
    Neutral σ w → ∃ l₀ D : ℕ, ∀ l ≥ l₀, ∀ (k : Type) [Field k] [CharP k p] [IsAlgClosed k],
      Crystalline p k σ w l D ∧ Low p k σ w l ∧
      ∀ (u : ℕ) (hr : Room w l u) (pos : 0 < (u : ℕ∞)),
        (∀ x : (std p k σ w l).BasePts, OnOrbit hr pos x) ∧
        ∃ B : Book k, B.Ordinary ∧ ∀ P : Space k, PerfectQP P →
          Supports p B ((actStd p k σ w hr pos).prod (.trivial _ P))
            (ptMap prod.fst ⁻¹' basicStd p k σ w l) (jetDim n E u) (jetDim n E l + (n : ℤ))
