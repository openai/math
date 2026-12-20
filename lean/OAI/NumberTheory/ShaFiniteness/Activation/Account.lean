module

public import OAI.NumberTheory.ShaFiniteness.ActData
public import OAI.NumberTheory.ShaFiniteness.Gauge.Ramp
public import OAI.NumberTheory.ShaFiniteness.Tensor.Fee
public import OAI.NumberTheory.ShaFiniteness.Slots

@[expose] public section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits EC

structure Account {E : Geo} {u : Param} (d : ActData E u) where
  bill : ℚ → (Fee d.script → ℝ) → ℝ
  isFee q : IsFee (bill q)
  congr {q f f'} :
    (∀ b : Fee d.script, b.Valid targetMenu → f b = f' b) → bill q f = bill q f'
  opening {C f} :
    1e30 * C ≤ u.L → Opening C d.script f → ∀ q, bill q f ≤ 1

end OAI.NumberTheory.ShaFiniteness
