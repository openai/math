module

public import OAI.NumberTheory.Langlands.LatticeModifications.Faster
public import OAI.NumberTheory.Langlands.LatticeModifications.Engine.API
public import OAI.NumberTheory.Langlands.LatticeModifications.CampusTake
import OAI.NumberTheory.Langlands.LatticeModifications.Frac
import OAI.NumberTheory.Langlands.LatticeModifications.SplitFacts

/-!
# Capacity at a stock
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Take

open Rates Engine Filter _root_.Topology

variable {Leg α : Type} [Fintype Leg] [DecidableEq α]
  (T : Take) (x : Badge → Chip) {I : Type*} {U : UFrame I} {m : I → Micro}
  (h : BigMicro U m) (c : ClockData Leg)
  (route : T.badges → α) (a : α)

include h

lemma capacity_tends : Tendsto
    (fun i => capacity c (w := T.stock x (m i)) (fun l => route l.1) a) U.f
    (𝓝 (∑ b : T.badges with route b = a,
      ((x b).width * WorkerSet.width (T.workers b)) / Fintype.card c.Variant)) := by
  unfold capacity stock Leaf
  rw [Finset.sum_filter]
  simp_rw [Fintype.sum_sigma]
  refine tendsto_finsetSum _ fun b _ => ?_
  by_cases e : route b = a
  · simp only [ite_eq_left e, ClockData.variantWidth, ← Finset.sum_div, ← Finset.mul_sum]
    refine (tendsto_const_nhds.mul ?_).div_const _
    refine (WorkerSet.tendsto_widthAt h (T.workers b)).congr (fun i => ?_)
    unfold WorkerSet.widthAt
    rw [← Finset.sum_filter]; exact Finset.sum_subtype _ (by simp) _
  · simp [e]

lemma often_few :
    ∀ᶠ i in U.f, (Fintype.card (T.stock x (m i)).Leaf : ℝ) ≤ (m i).lg ^ 10 := by
  have t : Tendsto m U.f (comap Micro.M atTop) := tendsto_comap_iff.mpr h
  filter_upwards [t.eventually T.few] with i hi
  exact hi x

end OAI.NumberTheory.Langlands.LatticeModifications.Take
