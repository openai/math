module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Belt
public import OAI.NumberTheory.Langlands.DG.Stem.Bay.Ride
public import OAI.NumberTheory.Langlands.DG.ArrowDiag
public import OAI.NumberTheory.Langlands.Probe.Shape

/-!
# Stability of trial comparisons through a probe leg
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open _root_.CategoryTheory DG


open Stem Probe

variable {I : Type} {U : UFrame I} [RoofLaw] [BUP.Law] [U.CI]
variable {b c : Bay U}
variable {ι : Type} {d : ι → ℕ}

def smoke (r : b.Ride c arrow) (X : b.sea.Obj) :=
  c.price.cost (r.low.ob X).arr

/-- Stability through a probe leg, for tests costing at most K at destination. -/
def Steams (c : Bay U) {X Y : (Probe.cat ℚ d b.sea).Obj}
    (_f : X ⟶ Y) : Prop :=
  ∀ (K : ℝ) (_ : 0 ≤ K) (ε : ℝ) (_ : 0 < ε),
    ∃ (S : Finset (ι → ℚ)) (δ : ℝ), (∀ x ∈ S, 0 ≤ x) ∧ 0 < δ ∧
      ∀ (r : b.Ride c arrow)
        (_ : ∀ V, c.price.mass ((r.low.ob V).ob true) ≤ K * b.price.mass V)
        (_ : ∀ x ∈ S, smoke r (Y.ob (corner d x)) ≤ δ),
        smoke r (X.ob (corner d 0)) ≤ ε

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
