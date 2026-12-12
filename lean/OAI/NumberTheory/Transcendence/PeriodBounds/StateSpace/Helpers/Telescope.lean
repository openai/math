module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Region

/-!
# Successive bounds
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Bond

open Filter Topology

lemma ratio_lt (a : Bond) : Real.exp (-a.rate) < 1 :=
  Real.exp_lt_one_iff.mpr (neg_neg_of_pos a.rate_pos)

/-- Bond with the same delay. -/
def telescope (a : Bond) : Bond :=
  { a with
    amp := a.amp / (1 - Real.exp (-a.rate))
    amp_nn := div_nonneg a.amp_nn (sub_nonneg.mpr a.ratio_lt.le) }

@[simp] lemma ready_telescope (a : Bond) (S : ℝ) (n : ℕ) :
    a.telescope.Ready S n ↔ a.Ready S n := Iff.rfl

lemma fee_add_nat (a : Bond) (n k : ℕ) :
    a.fee (k+n) = a.fee n * Real.exp (-a.rate) ^ k := by
  unfold fee
  rw [add_comm k, Nat.cast_add, mul_add, Real.exp_add, ← mul_assoc, ← Real.exp_nat_mul,
    mul_comm _ (k : ℝ)]

lemma tendsto_of_step {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {a : Bond} {S : ℝ} {f : ℕ → X}
    (h : ∀ n, a.Ready S n → dist (f (n+1)) (f n) ≤ a.fee n) :
    Tendsto f atTop (𝓝 (limUnder atTop f)) ∧
      ∀ ⦃n⦄, a.Ready S n → dist (limUnder atTop f) (f n) ≤ a.telescope.fee n := by
  have b {n} (hn : a.Ready S n) (k : ℕ) :
      dist (f (k+n)) (f (k+1+n)) ≤ a.fee n * Real.exp (-a.rate) ^ k := by
    rw [← fee_add_nat, dist_comm, add_right_comm]
    exact h _ (hn.later (Nat.le_add_left ..))
  obtain ⟨m,hm⟩ := (a.ready_eventually S).exists
  obtain ⟨x,g⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (f := fun n => f (n+m)) _ _ a.ratio_lt (b hm))
  have t := (tendsto_add_atTop_iff_nat m).mp g
  rw [t.limUnder_eq]
  refine ⟨t, fun n hn => ?_⟩
  have d := dist_le_of_le_geometric_of_tendsto _ _ a.ratio_lt
    (b hn) ((tendsto_add_atTop_iff_nat n).mpr t) 0
  rw [dist_comm]
  simpa [fee, telescope, mul_div_right_comm] using d

end OAI.NumberTheory.Transcendence.PeriodBounds.Bond
