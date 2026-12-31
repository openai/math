module

public import OAI.NumberTheory.Langlands.LatticeModifications.Touchdown.Budget
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Tempo
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Wick

/-!
The Sleeve policy.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve

open Supply Filter
open scoped Topology

variable {I : Type} {U : UFrame I}

/-- A low policy to be used with Scheme on a deck:
absolute width budget over the entire mixed usage inventory +
only lit lanes may use dust, there only Wick dust.

This does not render the surrounding deck literally a Sleeve
deck, or delete any tokens from consideration for comparisons.
It trims the presentation. -/
structure tailor (t : Tempo U) (lit : ℕ → Bool) (A : I → Tokens) : Prop where
  bright : ∀ᶠ i in U.f, ∀ a ∈ A i,
    (lit a.addr.lane = true ∧ a.wick = true) ∨ ∀ F, a.kind ≠ .dust F
  cheap : Tendsto
    (fun i => Touchdown.fee (A i) / (((t.design.seq i).n : ℝ)^2))
    U.f (𝓝 0)

end OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve
