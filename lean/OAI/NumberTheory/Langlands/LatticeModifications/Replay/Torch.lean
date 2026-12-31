module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Reed
public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Frame

/-! # Fruitful reading -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open Recording
open scoped Ac

variable {E : Ac.{0}} [Abel E] {T : E} {L : Type} [Fintype L]

structure Torch (b : Reed E) (Y : L → E) (read : L → E → ℝ) (N gain cost : ℝ) : Prop where
  hi (l) : b.hi (-N) (Y l)
  lo (l) : b.lo 16 (Y l)
  soft : ∃ a : L → ℝ, (∀ l, b.Soft (Y l) (a l)) ∧ ∑ l, a l ≤ cost
  score : gain ≤ ∑ l, |read l (Y l)|

/-- A profitable layer choice after choosing any tag order.
Costs global (not rank-normalized). -/
def Fruit (b : Reed E) {J : Type} [Fintype J] (F : Frame T J)
    (read : Label J → E → ℝ) (gain cost : ℝ) : Prop :=
  ∀ [LinearOrder J], ∀ N : ℝ, 128 ≤ N →
    ∃ P : Layers T (Label J), Torch b P.obj read N gain cost ∧
      P.Valid ∧ ∀ e : ℝ, cost ≤ N * (e * b.r T) → F.Trim P b.r e

end OAI.NumberTheory.Langlands.LatticeModifications.Replay
