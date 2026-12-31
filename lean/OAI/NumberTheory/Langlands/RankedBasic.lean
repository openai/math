module

public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Order.ModularLattice
public import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Tactic.Linarith

/-!
# Ranked lattices

See Paper 7, wave-ranks, Wflag:sec:AR1 and Paper 1, ambient ("Two filtrations").
We allow unbounded lattices and signed lengths. When discussing flags we
use on each bounded lattice the normalization `rk ⊥ = 0`.

## Structure conventions

* `Ranked` is an additional typeclass on a lattice. It determines
  `Ranked.metricSpace`, not a global instance since some lattices already
  have other metrics.
* Types with the rank metric as their usual metric can install `RankMetric`,
  which is also automatic inside `letI := Ranked.metricSpace α`.
* `RankCC` = completeness of intervals in the rank metric.
* `CutOK` on a ranked complete lattice = completeness of intervals
  plus normalization.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

/-- Strictly increasing valuation (length, or rank). -/
class Ranked (α : Type*) [Lattice α] where
  rk : α → ℝ
  rk_strictMono : StrictMono rk
  rk_sup_add_rk_inf (x y : α) : rk (x ⊔ y) + rk (x ⊓ y) = rk x + rk y

export Ranked (rk rk_strictMono rk_sup_add_rk_inf)

variable {α : Type*} [Lattice α] [Ranked α] {x y z : α}

theorem rk_mono : Monotone (rk : α → ℝ) := rk_strictMono.monotone

theorem eq_of_le_of_rk_ge (h : x ≤ y) (e : rk y ≤ rk x) : x = y :=
  h.eq_or_lt.resolve_right fun h => e.not_gt (rk_strictMono h)

/-- Directed gap. -/
def gap (x y : α) : ℝ := rk x - rk (x ⊓ y)

theorem gap_eq (x y : α) : gap x y = rk (x ⊔ y) - rk y := by
  unfold gap
  linarith [rk_sup_add_rk_inf x y]

theorem gap_nonneg (x y : α) : 0 ≤ gap x y :=
  sub_nonneg_of_le (rk_mono inf_le_left)

@[simp] theorem gap_nonpos : gap x y ≤ 0 ↔ x ≤ y := by
  unfold gap
  rw [sub_nonpos]
  exact ⟨fun h => inf_eq_left.mp (eq_of_le_of_rk_ge inf_le_left h),
    fun h => by rw [inf_eq_left.mpr h]⟩

@[simp] theorem gap_eq_zero : gap x y = 0 ↔ x ≤ y := by
  rw [le_antisymm_iff, and_iff_left (gap_nonneg x y), gap_nonpos]

@[simp] theorem gap_self (x : α) : gap x x = 0 :=
  gap_eq_zero.mpr le_rfl

theorem gap_mono_left (h : x ≤ y) (z : α) : gap x z ≤ gap y z := by
  rw [gap_eq, gap_eq]
  exact sub_le_sub (rk_mono (sup_le_sup h le_rfl)) le_rfl

theorem gap_anti_right (h : y ≤ z) (x : α) : gap x z ≤ gap x y :=
  sub_le_sub_left (rk_mono (inf_le_inf_left _ h)) _

theorem gap_triangle (x y z : α) : gap x z ≤ gap x y + gap y z := by
  apply le_trans _ (add_le_add le_rfl (gap_mono_left (inf_le_right (a := x)) z))
  unfold gap
  linarith [show rk (x ⊓ y ⊓ z) ≤ rk (x ⊓ z) from rk_mono (inf_le_inf inf_le_left le_rfl)]

/-- Rank distance. -/
def rdist (x y : α) : ℝ := gap x y + gap y x

theorem rdist_comm (x y : α) : rdist x y = rdist y x := add_comm ..

theorem rdist_triangle (x y z : α) : rdist x z ≤ rdist x y + rdist y z := by
  unfold rdist
  linarith [gap_triangle x y z, gap_triangle z y x]

theorem gap_le_rdist (x y : α) : gap x y ≤ rdist x y :=
  le_add_of_nonneg_right (gap_nonneg y x)

theorem rdist_nonneg (x y : α) : 0 ≤ rdist x y :=
  (gap_nonneg x y).trans (gap_le_rdist x y)

@[simp] theorem rdist_self (x : α) : rdist x x = 0 := by simp [rdist]

@[simp] theorem rdist_eq_zero : rdist x y = 0 ↔ x = y := by
  rw [rdist, add_eq_zero_iff_of_nonneg (gap_nonneg ..) (gap_nonneg ..), gap_eq_zero,
    gap_eq_zero, le_antisymm_iff]

theorem rdist_eq (x y : α) : rdist x y = rk (x ⊔ y) - rk (x ⊓ y) := by
  rw [rdist, gap, gap_eq, sup_comm]
  linarith

theorem rdist_of_le (h : x ≤ y) : rdist x y = rk y - rk x := by
  rw [rdist_eq, sup_eq_right.mpr h, inf_eq_left.mpr h]

variable (α) in
/-- Metric space from rank distance. -/
@[instance_reducible] def Ranked.metricSpace : MetricSpace α where
  dist := rdist
  dist_self := rdist_self
  dist_comm := rdist_comm
  dist_triangle := rdist_triangle
  eq_of_dist_eq_zero := rdist_eq_zero.mp

/-- Compatibility marker: the usual metric is the rank metric. -/
class RankMetric (α : Type*) [Lattice α] [Ranked α] [MetricSpace α] : Prop where
  dist_eq_rdist (x y : α) : dist x y = rdist x y

export RankMetric (dist_eq_rdist)

instance : @RankMetric α _ _ (Ranked.metricSpace α) := by
  let := Ranked.metricSpace α
  exact ⟨fun _ _ => rfl⟩

theorem metric_eq_ranked [m : MetricSpace α] [RankMetric α] : m = Ranked.metricSpace α := by
  ext x y
  exact dist_eq_rdist x y

/-- Rank metric completeness on bounded intervals. -/
class RankCC (α : Type*) [Lattice α] [Ranked α] : Prop where
  complete (x y : α) : letI := Ranked.metricSpace α; IsComplete (Set.Icc x y)

/-- A normalized complete rank on an order-complete lattice. -/
class CutOK (α : Type*) [CompleteLattice α] [Ranked α] : Prop extends RankCC α where
  rk_bot : rk (⊥ : α) = 0

export CutOK (rk_bot)
attribute [simp] CutOK.rk_bot

instance (priority := 100) : IsModularLattice α where
  sup_inf_le_assoc_of_le {x} y {z} h := by
    refine (eq_of_le_of_rk_ge (x := x ⊔ y ⊓ z) (y := (x ⊔ y) ⊓ z) ?_ ?_).ge
    · exact le_inf (sup_le_sup le_rfl inf_le_left) (sup_le h inf_le_right)
    · have h₁ := rk_sup_add_rk_inf x (y ⊓ z)
      have h₂ := rk_sup_add_rk_inf (x ⊔ y) z
      rw [show x ⊓ (y ⊓ z) = x ⊓ y by
        rw [← inf_assoc, inf_eq_left.mpr (inf_le_left.trans h)]] at h₁
      rw [sup_assoc, sup_eq_right.mpr (h.trans le_sup_right)] at h₂
      linarith [rk_sup_add_rk_inf x y, rk_sup_add_rk_inf y z]

theorem gap_sup_add_gap_inf (x y u v : α) :
    gap (x ⊔ y) (u ⊔ v) + gap (x ⊓ y) (u ⊓ v) ≤ gap x u + gap y v := by
  unfold gap
  have hj : rk ((x ⊓ u) ⊔ (y ⊓ v)) ≤ rk ((x ⊔ y) ⊓ (u ⊔ v)) :=
    rk_mono (le_inf (sup_le_sup inf_le_left inf_le_left) (sup_le_sup inf_le_right inf_le_right))
  rw [inf_inf_inf_comm]
  linarith [rk_sup_add_rk_inf (x ⊓ u) (y ⊓ v), rk_sup_add_rk_inf x y]

theorem rdist_sup_add_rdist_inf (x y u v : α) :
    rdist (x ⊔ y) (u ⊔ v) + rdist (x ⊓ y) (u ⊓ v) ≤ rdist x u + rdist y v := by
  unfold rdist
  linarith [gap_sup_add_gap_inf x y u v, gap_sup_add_gap_inf u v x y]

theorem abs_rk_sub_le_rdist (x y : α) : |rk x - rk y| ≤ rdist x y := by
  rw [rdist_eq, abs_sub_le_iff]
  exact ⟨sub_le_sub (rk_mono le_sup_left) (rk_mono inf_le_right),
    sub_le_sub (rk_mono le_sup_right) (rk_mono inf_le_left)⟩

theorem rk_nonneg {β : Type*} [CompleteLattice β] [Ranked β] [CutOK β] (x : β) :
    0 ≤ rk x := by
  simpa using rk_mono (bot_le (a := x))

end OAI.NumberTheory.Langlands
