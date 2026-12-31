module

public import OAI.NumberTheory.Langlands.LatticeModifications.Engine.API
public import OAI.NumberTheory.Langlands.LatticeModifications.CampusTake
public import OAI.NumberTheory.Langlands.LatticeModifications.Faster
import OAI.NumberTheory.Langlands.LatticeModifications.Frac

/-!
# Tagging workers by badge for engine capacity
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Take
open Engine Rates Filter _root_.Topology

variable {Leg α : Type} [Fintype Leg]
    (T : Take) (x : Badge → Chip) (c : ClockData Leg)
    (m : Micro) {route : T.badges → α}

lemma capacity_nn (tag : (T.stock x m).Leaf → α) (a : α) : 0 ≤ capacity c tag a :=
  Finset.sum_nonneg fun _ _ => by split <;> positivity

lemma capacity_route (h : Function.Injective route) (b : T.badges) :
    capacity c (w := T.stock x m) (fun l => route l.1) (route b) =
      ((x b).width * WorkerSet.widthAt (T.workers b) m) / Fintype.card c.Variant := by
  classical
  unfold capacity
  change (∑ _ : T.Leaf m, _) = _
  rw [Fintype.sum_sigma, Fintype.sum_eq_single b]
  · simp only [↓reduceIte]
    unfold WorkerSet.widthAt
    rw [Finset.mul_sum, Finset.sum_div, ← Fintype.sum_subtype_add_sum_subtype
      (fun j : m.Worker => T.workers b j.1 = true)]
    refine (add_zero _).symm.trans (congrArg₂ (·+·) ?_ ?_)
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [ite_eq_left j.2]
      rfl
    · refine (Finset.sum_eq_zero fun j _ => ?_).symm
      rw [ite_eq_right j.2, mul_zero, zero_div]
  · intro b' hb'
    have : route b' ≠ route b := fun eq => hb' (h eq)
    simp [this]


lemma tendsto_capacity_route {I : Type*} {U : UFrame I} {m : I → Micro}
    (big : BigMicro U m) (h : Function.Injective route) (b : T.badges) :
    Tendsto (fun i => capacity c (w := T.stock x (m i)) (fun l => route l.1) (route b)) U.f
      (𝓝 (((x b).width * WorkerSet.width (T.workers b)) / Fintype.card c.Variant)) := by
  simp only [T.capacity_route x c _ h]
  exact ((WorkerSet.tendsto_widthAt big _).const_mul _).div_const _

end OAI.NumberTheory.Langlands.LatticeModifications.Take
