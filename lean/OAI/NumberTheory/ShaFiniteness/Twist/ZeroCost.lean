module

public import OAI.NumberTheory.ShaFiniteness.Twist.Approx
public import OAI.NumberTheory.ShaFiniteness.Twist.Zero

/-!
# Cost certificate for the auxiliary-point construction
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Seed
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Module Real Filter

lemma zero_cost [Pads] (E : Geo) (S : Finset Nat.Primes) (good : ∀ p ∉ S, E.Good p) :
    ∀ᶠ u in large, ∀ (p : Nat.Primes) (M : ℕ) (T : Twist E),
      Input E S u p M T →
      ∃ (L : Amb) (_ : NumberField L), T.Defined L 0 ∧ grid M ≤ Defined E L ∧
        adelicCost L ≤ u.P ^ 210 := by
  filter_upwards [Param.tendsto_P.eventually (eventually_ge_atTop (∑ p ∈ S, log p.val))]
    with u hu p M T h
  have : NeZero M := ⟨(p.property.pos.trans_le h.ple).ne'⟩
  refine ⟨T.splitting M,inferInstance,T.defined_splitting _,T.grid_splitting _,?_⟩
  have : 0 ≤ log (finrank ℚ (T.splitting M)) := log_nonneg
    (Nat.one_le_cast.mpr finrank_pos)
  unfold adelicCost
  grw [h.killed.rdLog_splitting S good, h.killed.log_finrank_splitting,
    hu, h.logM]
  money

end OAI.NumberTheory.ShaFiniteness.Seed
