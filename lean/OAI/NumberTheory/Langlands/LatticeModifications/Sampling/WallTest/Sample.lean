module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Trial
public import OAI.NumberTheory.Langlands.LatticeModifications.Patrol

/-!
# Sampling conclusion

At two fixed depths, `c < d`. `c` is a safety margin; `d` is
the `D₀` of Sampling. Lists at every small slope cutoff. This module
is just syntax, including fields for the meanings of safety,
admissibility and the plaque regions.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

variable {J D : Type} [Group J] [TopologicalSpace J] [MulAction Jᵐᵒᵖ D]

/-- Parameters of a sampling problem. -/
structure WallTest (P : Plaques J D) (X : Type) where
  /-- Effective dimension. -/
  dim : ℕ
  /-- Calibrated integral. -/
  I : ℝ
  /-- Haar weight used for counting trials. -/
  wt : PlaqueRoot P → ℝ
  /-- Native ball at depth. -/
  ball : X → ℝ → Set X
  /-- Safety of a trial at depth. -/
  safe : P.Stone → X → ℝ → Prop
  /-- Hypotheses on a potential at a label with a given stop. -/
  admissible : P.Stone → EReal → (X → EReal) → Prop

namespace WallTest
open Filter Topology

variable {P : Plaques J D} {X : Type} [SMul J X] (T : WallTest P X)

/-- The list. A finite set of templates; each with an event of labels, compact
open subgroup and finite list of trials. For a given synthetic label, the trials
available are the transports by the elements occurring at it.

Success tested across any family of labels. The floor test assumes the finite
real global infimum under study is separated from stop. The `Patrol.Hits`
condition even permits restricting, per template, to any transversal. -/
structure Works (ξ ε c d j : ℝ) (L : Patrol P X) : Prop where
  count : j ^ T.dim * L.total T.wt ≤ (1 + ε)*T.I
  safety : ∀ a r, ∀ x ∈ L.trial r, ∀ g ∈ (L.plaque r).occ a,
    T.safe a (g • x) c
  success {ι : Type} (a : ι → P.Stone) (b : EReal) (u : ι → X → EReal) (F : ℝ) :
    (∀ i, T.admissible (a i) b (u i)) →
    min b (⨅ i, ⨅ x, u i x) = F →
    ↑(F + ξ : ℝ) < b →
    ∃ i, L.Hits (a i) (fun g x =>
      Tested c d j (F+ξ) (fun s => sInf (u i '' T.ball (g • x) s)))

def HasList (ξ ε c d j : ℝ) : Prop :=
  ∃ L, T.Works ξ ε c d j L

/-- Sampling in absolute depth units. -/
def Samples : Prop :=
  ∀ ξ > 0, ∀ ε > 0,
    ∃ c d, 0 < c ∧ c < d ∧
      ∀ᶠ j in 𝓝[>] (0 : ℝ), T.HasList ξ ε c d j

end WallTest
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
