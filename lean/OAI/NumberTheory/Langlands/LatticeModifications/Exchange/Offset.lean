module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Square.Wrap
public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Block
public import OAI.NumberTheory.Langlands.Theta

/-!
# Vertex voltage offset on a swap

Conventions: voltage is valuation of the low-block determinant,
from actual to meromorphic frames (`actual * change = meromorphic`).
Positive offset belongs to the step brought forward. The `K` matrix
acts from actual second step before the swap to actual first step after it.
Subtract the central normalization: divided by full rank, and scaled
by the size of the low block.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange

open _root_.OAI.NumberTheory.Langlands.Witt

variable {n p : ℕ} {E : Type} [Fact p.Prime]
  {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CharP K p] [PerfectRing K p]

local notation "A" => WittVector p (unitBall K)
local notation "R" => Witt.Frame p K

def Square.offset (d : Square n E A) (x y : Step n E) (γ α : Tag p K) : ℝ :=
  (-Real.log ‖Untilt.eval α.primitive
      (y.block y.factor false (d.K x γ.α)).det‖) -
    (-Real.log ‖Untilt.eval α.primitive γ.α‖) *
      Fintype.card (x.BlockIdx y.factor true) / n * Fintype.card (y.BlockIdx y.factor false)

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange
