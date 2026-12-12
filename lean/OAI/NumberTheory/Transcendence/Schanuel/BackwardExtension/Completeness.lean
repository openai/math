module

public import OAI.Analysis.DirectedMetric
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.DiagonalClosure

/-!
# Completeness of normal states

Symmetrize the directed cost on normal states to obtain a metric. For a free ultrafilter
this space is complete.
-/

@[expose] public noncomputable section

open OAI.Analysis OAI.Analysis.DirectedMetric

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth
open scoped Alphabet

namespace BackwardExtension

open Filter Topology

variable {ι : Type*} {B : ScaledFamily ι} [StateSpace.Facts]
variable {X : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]

/-- States normal relative to `r`. The symmetrized defect gives the metric on this space. -/
@[ext]
structure NormalState (r : LimitState B X) where
  node : LimitState B X
  here : LimitState.Here r node

namespace NormalState

variable {r : LimitState B X}

lemma band (x : NormalState r) : x.node.Band 0 1 := x.here.band
lemma normal (x : NormalState r) : LimitState.Normal r x.node := x.here.normal

instance : SemilatticeInf (NormalState r) where
  le x y := x.node ≤ y.node
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h g := NormalState.ext (le_antisymm h g)
  inf x y := ⟨x.node ⊓ y.node,x.band.inf y.band,x.normal.inf y.normal⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf

lemma le_iff {x y : NormalState r} : x ≤ y ↔ x.node ≤ y.node := Iff.rfl

local notation "ofR" => algebraMap ℝ (RealGerm B.U)

def cost (x y : NormalState r) := (x.node.D y.node).toReal

@[simp] lemma cost_real (x y : NormalState r) : ofR (cost x y) = x.node.D y.node :=
  (x.normal.symm.trans y.normal).locality.D_real

lemma cost_nonneg (x y : NormalState r) : 0 ≤ cost x y := by
  rw [← (algebraMap_strictMono (RealGerm B.U)).le_iff_le,map_zero,cost_real]
  exact LimitState.D_nonneg ..

lemma cost_zero {x y : NormalState r} : cost x y = 0 ↔ x ≤ y := by
  rw [← (algebraMap_strictMono (RealGerm B.U)).injective.eq_iff,map_zero,cost_real,le_iff,LimitState.le_def]

lemma cost_triangle (x y z : NormalState r) : cost x z ≤ cost x y + cost y z := by
  rw [← (algebraMap_strictMono (RealGerm B.U)).le_iff_le,map_add,cost_real,cost_real,cost_real]
  exact LimitState.D_triangle ..

instance : MetricSpace (NormalState r) where
  dist x y := cost x y + cost y x
  dist_self x := by rw [cost_zero.mpr le_rfl,add_zero]
  dist_comm _ _ := add_comm ..
  dist_triangle x y z := by linarith [cost_triangle x y z,cost_triangle z y x]
  eq_of_dist_eq_zero {x y} h := by
    change cost x y + cost y x = 0 at h
    rw [add_eq_zero_iff_of_nonneg (cost_nonneg x y) (cost_nonneg y x),
      cost_zero,cost_zero] at h
    exact le_antisymm h.1 h.2

lemma dist_eq (x y : NormalState r) : dist x y = cost x y + cost y x := rfl

lemma cost_le_dist (x y : NormalState r) : cost x y ≤ dist x y :=
  le_add_of_nonneg_right (cost_nonneg y x)

lemma D_le_iff (x y : NormalState r) (ε : ℝ) : x.node.D y.node ≤ ofR ε ↔ cost x y ≤ ε := by
  rw [← cost_real,(algebraMap_strictMono (RealGerm B.U)).le_iff_le]

lemma tendsto {p : ℕ → NormalState r} {x : NormalState r} :
    Tendsto p atTop (𝓝 x) ↔
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      (p n).node.D x.node ≤ ofR ε ∧ x.node.D (p n).node ≤ ofR ε := by
  simp only [D_le_iff,Metric.tendsto_nhds]
  refine ⟨fun h ε hε => ?_,fun h ε hε => ?_⟩
  · filter_upwards [h ε hε] with n hn
    exact ⟨(cost_le_dist ..).trans hn.le,
      ((cost_le_dist ..).trans_eq (dist_comm ..)).trans hn.le⟩
  · filter_upwards [h (ε/3) (by positivity)] with n hn
    rw [dist_eq]
    linarith [hn.1,hn.2]

instance [CAT.UL.Free B.U] : CompleteSpace (NormalState r) := by
  apply UniformSpace.complete_of_cauchySeq_tendsto
  intro p hp
  obtain ⟨x,hx,h⟩ := LimitState.complete_here (fun n => (p n).node) (fun n => (p n).here)
    (fun ε hε => by
      obtain ⟨N,h⟩ := Metric.cauchySeq_iff.mp hp ε hε
      exact ⟨N, fun m hm n hn => (D_le_iff ..).mpr ((cost_le_dist ..).trans
        (h _ hm _ hn).le)⟩)
  exact ⟨⟨x,hx⟩,tendsto.mpr h⟩

def orderedDistance (r : LimitState B X) : OrderedDistance (NormalState r) where
  D := cost
  nonneg := cost_nonneg
  zero_iff := cost_zero
  chain h g := by
    rw [← (algebraMap_strictMono (RealGerm B.U)).injective.eq_iff,map_add,cost_real,cost_real,cost_real]
    rw [le_iff] at h g
    rw [LimitState.D_of_le (h.trans g),LimitState.D_of_le g,LimitState.D_of_le h,sub_add_sub_cancel]
  triangle := cost_triangle
  symm := dist_eq

@[simp] lemma orderedDistance_D_real (x y : NormalState r) : ofR ((orderedDistance r).D x y) = x.node.D y.node :=
  cost_real x y

end NormalState
end BackwardExtension
end OAI.NumberTheory.Transcendence.Schanuel
