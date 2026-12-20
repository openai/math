module

public import OAI.NumberTheory.ShaFiniteness.Ops.Theory
import OAI.NumberTheory.ShaFiniteness.Ops.BasicProof
import OAI.NumberTheory.ShaFiniteness.Ops.Asymptote
import OAI.NumberTheory.ShaFiniteness.Flags.Chamber

/-!
# The vertical price theorem
-/

public section

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR

variable [TapeTheory] [FlagTheory.{1}]

theorem priceTheory : PriceTheory := by
  let := basicPriceTheory
  refine { diag := fun S _ hp _ hx => S.price_const hp hx
           asymptote := fun S _ hp => S.asymptote_price hp
           inc := ?_ }
  intro D S p hp I J hd c d hc kd
  let Q := S.meter.eval ∘ c
  let R := S.meter.eval ∘ d
  have hQ : ∀ v, Lives S.cheapLattice (Q v) := fun v => S.cheap_eval _
  have hR : ∀ v, Lives S.cheapLattice (R v) := fun v => S.cheap_eval _
  refine le_trans (le_add_of_nonneg_right (Finset.sum_nonneg ?_)) (S.increment hp hQ hR)
  intro v _
  apply mul_nonneg v.weight_pos.le
  rw [pair_comm]
  refine le_trans (Finset.sum_nonneg ?_) (S.support_lives hp Q (hR v))
  intro u _
  exact mul_nonneg u.weight_pos.le (S.meter.pair_eval_disjoint (hc u) (kd v) hd).ge

end OAI.NumberTheory.ShaFiniteness
