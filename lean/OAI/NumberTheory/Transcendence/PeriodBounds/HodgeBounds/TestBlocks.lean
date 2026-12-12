module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.RouteBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.SpreadPackets

/-! # Selecting and ordering the blocks
*Arithmetic estimates* H and K. From WindingLayout.
-/
@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

variable [Digit] {V : Chapel}

/-- The blocks for one loop (fixed format). -/
structure TestBlocks (V : Chapel) where
  B : Type
  [eqB : DecidableEq B]
  [finB : Fintype B]
  key : B → V.J

attribute [instance] TestBlocks.eqB TestBlocks.finB

abbrev TestBlocks.f (b : TestBlocks V) (j : b.B) := V.f (b.key j)
abbrev TestBlocks.rank (b : TestBlocks V) (j : b.B) := (b.f j).I

abbrev Chapel.allBlocks (V : Chapel) : TestBlocks V where
  B := V.J
  key j := j

abbrev Chapel.oneBlock (V : Chapel) (j : V.J) : TestBlocks V where
  B := Unit
  key _ := j

abbrev Chapel.BlockOrders (V : Chapel) :=
  ∀ b : TestBlocks V, FullOrder (Sigma b.rank)

/-- Standard schedule. Grouped order. -/
def Chapel.baseline (V : Chapel) : V.BlockOrders :=
  fun b => (FullOrder.std b.B).sigma (fun _ => FullOrder.std _)

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
