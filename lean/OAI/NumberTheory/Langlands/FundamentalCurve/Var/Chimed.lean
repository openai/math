module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Chime
public import OAI.NumberTheory.Langlands.Degree.CapacityRecovery

/-!
# Hinge certificate and value
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N} {m n : Machine D.P} {E F : N}

variable {w w' : Ctx Noise} {V : Voice D} {g : Gallery D}
variable {C : Ac.{0}} [Abel C] [Tensor C] [Measured C] [LengthComplete C]

open scoped Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Matching Ranked Filter Topology
variable {ι : Type}

open scoped NNReal
variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

/-- Exact price on an interval with specified atomic slopes. -/
structure Chimed (d : Degree L) (a : L) (s : Finset ι)
    (width slope : ι → ℝ) : Prop where
  rank : rk a = ∑ j ∈ s, width j
  capacity (t : ℝ) :
    d.capacity a t = ∑ j ∈ s, width j * max (t + slope j) 0

namespace Chimed

variable {d : Degree L} {a : L} {s : Finset ι} {width slope : ι → ℝ}

lemma ofHigh (rank : rk a = ∑ j ∈ s, width j)
    (p : ∀ t, ∀ᶠ k : ℝ≥0 in atTop,
      hm d t [(k,a)] = ∑ j ∈ s, width j * max (t + slope j) 0) :
    Chimed d a s width slope where
  rank := rank
  capacity t := by
    refine tendsto_nhds_unique_of_eventuallyEq (d.tendsto_capacity_penalize_top a t)
      tendsto_const_nhds ?_
    filter_upwards [p t] with k h
    rw [hm,d.add_charges_penalize] at h
    simpa using h

lemma value (h : Chimed d a s width slope) :
    d a = ↑(∑ j ∈ s, width j * slope j) := by
  refine tendsto_nhds_unique_of_eventuallyEq (d.tendsto_capacity_sub a)
    tendsto_const_nhds ?_
  obtain ⟨m,r⟩ := ((Set.finite_range (fun j : ↑s => -slope j))).bddAbove
  filter_upwards [eventually_ge_atTop m] with t ht
  congr 1
  rw [h.capacity,h.rank,Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have l : -slope j ≤ t := le_trans (r ⟨⟨j,hj⟩,rfl⟩) ht
  rw [max_eq_left (by linarith)]
  ring

lemma single {j} (h : Chimed d a {j} width slope) :
    d a = ↑(rk a * slope j) ∧ ∀ b ≤ a, d b ≤ ↑(rk b * slope j) := by
  constructor
  · rw [h.value,h.rank,Finset.sum_singleton, Finset.sum_singleton]
  intro b hb
  have l := d.reward_le_capacity (-slope j) hb
  rw [h.capacity,Finset.sum_singleton,neg_add_cancel,max_self,mul_zero,
    Degree.reward,neg_mul,mul_comm (slope j)] at l
  simpa using (EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).mpr l

end Chimed
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
