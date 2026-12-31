module

public import OAI.NumberTheory.Langlands.RankedBasic
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith

/-!
# Monotone convergence in ranked lattices

See P7 Wflag:sec:AR1.
-/

@[expose] public section

noncomputable section

open Set Filter Topology OrderDual

namespace OAI.NumberTheory.Langlands

section

variable {α : Type*} [Lattice α] [Ranked α] [MetricSpace α] [RankMetric α]

theorem isComplete_Icc_rk [RankCC α] (x y : α) : IsComplete (Icc x y) := by
  rw [metric_eq_ranked (α := α)]
  exact RankCC.complete x y

theorem RankMetric.rankCC (h : ∀ x y : α, IsComplete (Icc x y)) : RankCC α := by
  rw [metric_eq_ranked (α := α)] at h
  exact ⟨h⟩

theorem lipschitz_rk : LipschitzWith 1 (rk : α → ℝ) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    simpa only [dist_eq_rdist x, Real.dist_eq, NNReal.coe_one, one_mul] using abs_rk_sub_le_rdist x y

theorem continuous_rk : Continuous (rk : α → ℝ) := lipschitz_rk.continuous

theorem dist_sup_add_dist_inf (x y u v : α) :
    dist (x ⊔ y) (u ⊔ v) + dist (x ⊓ y) (u ⊓ v) ≤ dist x u + dist y v := by
  simp only [dist_eq_rdist]
  exact rdist_sup_add_rdist_inf ..

private theorem dist_sort_le (p q : α × α) :
    dist (p.1 ⊔ p.2) (q.1 ⊔ q.2) + dist (p.1 ⊓ p.2) (q.1 ⊓ q.2) ≤
      ↑(2 : NNReal) * dist p q := by
  refine (dist_sup_add_dist_inf ..).trans ?_
  rw [Prod.dist_eq, NNReal.coe_ofNat, two_mul]
  exact add_le_add (le_max_left ..) (le_max_right ..)

theorem lipschitz_rk_inf : LipschitzWith 2 (fun p : α × α => p.1 ⊓ p.2) :=
  LipschitzWith.of_dist_le_mul fun p q =>
    (le_add_of_nonneg_left dist_nonneg).trans (dist_sort_le p q)

theorem lipschitz_rk_sup : LipschitzWith 2 (fun p : α × α => p.1 ⊔ p.2) :=
  LipschitzWith.of_dist_le_mul fun p q =>
    (le_add_of_nonneg_right dist_nonneg).trans (dist_sort_le p q)

variable (α) in
theorem RankMetric.topologicalLattice : TopologicalLattice α where
  continuous_inf := lipschitz_rk_inf.continuous
  continuous_sup := lipschitz_rk_sup.continuous

theorem continuous_gap : Continuous fun p : α × α => gap p.1 p.2 :=
  (continuous_rk.comp continuous_fst).sub (continuous_rk.comp lipschitz_rk_inf.continuous)

variable (α) in
theorem RankMetric.orderClosedTopology : OrderClosedTopology α where
  isClosed_le' := by simpa only [gap_eq_zero] using (isClosed_eq continuous_gap
    (continuous_const (y := (0 : ℝ))))

attribute [local instance] RankMetric.orderClosedTopology

variable (α) in
theorem RankMetric.rankCC_of_completeSpace [CompleteSpace α] : RankCC α :=
  RankMetric.rankCC (α := α) fun _ _ => isClosed_Icc.isComplete

variable (α) in
theorem RankMetric.completeSpace [BoundedOrder α] [RankCC α] : CompleteSpace α := by
  apply completeSpace_of_isComplete_univ
  simpa using isComplete_Icc_rk (⊥ : α) ⊤

end

/-! ### Order dual

For order duality, reverse the sign of the rank up to a constant. The
constant is chosen to preserve normalization for bounded lattices.
-/

section Dual

variable {α : Type*} [Lattice α] [Ranked α]

open scoped Classical in
def Ranked.dualOffset (α : Type*) [Lattice α] [Ranked α] : ℝ :=
  if BddBelow (range (rk : α → ℝ)) ∧ BddAbove (range (rk : α → ℝ)) then
    (⨅ x : α, rk x) + (⨆ x : α, rk x)
  else 0

instance : Ranked αᵒᵈ where
  rk x := Ranked.dualOffset α - rk (ofDual x)
  rk_strictMono x y h := sub_lt_sub_left (rk_strictMono (show ofDual y < ofDual x from h)) _
  rk_sup_add_rk_inf x y := by
    rw [ofDual_sup, ofDual_inf]
    linarith [rk_sup_add_rk_inf (ofDual x) (ofDual y)]

theorem rk_toDual (x : α) : rk (toDual x) = Ranked.dualOffset α - rk x := rfl

@[simp] theorem gap_toDual (x y : α) : gap (toDual x) (toDual y) = gap y x := by
  rw [gap, rk_toDual, ← toDual_sup, rk_toDual, gap_eq, sup_comm y x]
  linarith

@[simp] theorem rdist_toDual (x y : α) : rdist (toDual x) (toDual y) = rdist x y := by
  rw [rdist, gap_toDual, gap_toDual, add_comm, rdist]

instance [MetricSpace α] [RankMetric α] : RankMetric αᵒᵈ where
  dist_eq_rdist x y := (dist_eq_rdist (ofDual x) (ofDual y)).trans (rdist_toDual ..).symm

instance [RankCC α] : RankCC αᵒᵈ := by
  let := Ranked.metricSpace α
  refine RankMetric.rankCC fun x y => ?_
  change IsComplete {z : α | z ≤ ofDual x ∧ ofDual y ≤ z}
  rw [show {z : α | z ≤ ofDual x ∧ ofDual y ≤ z} = Icc (ofDual y) (ofDual x) from
    Set.ext fun _ => and_comm]
  exact isComplete_Icc_rk (ofDual y) (ofDual x)

theorem Ranked.dualOffset_eq [BoundedOrder α] :
    dualOffset α = rk (⊥ : α) + rk (⊤ : α) := by
  have hl : IsLeast (range (rk : α → ℝ)) (rk (⊥ : α)) :=
    ⟨mem_range_self _, by rintro _ ⟨x, rfl⟩; exact rk_mono bot_le⟩
  have hu : IsGreatest (range (rk : α → ℝ)) (rk (⊤ : α)) :=
    ⟨mem_range_self _, by rintro _ ⟨x, rfl⟩; exact rk_mono le_top⟩
  unfold dualOffset
  rw [ite_eq_left ⟨hl.bddBelow, hu.bddAbove⟩]
  exact congrArg₂ _ hl.csInf_eq hu.csSup_eq

end Dual

instance {α : Type*} [CompleteLattice α] [Ranked α] [CutOK α] : CutOK αᵒᵈ where
  rk_bot := by
    rw [← toDual_top, rk_toDual, Ranked.dualOffset_eq, rk_bot, zero_add, sub_self]

section LUB

variable {α : Type*} [Lattice α] [Ranked α] [RankCC α]

attribute [local instance] RankMetric.orderClosedTopology

private theorem exists_lub_directed [MetricSpace α] [RankMetric α]
    (s : Set α) [(atTop (α := s)).NeBot] (hb : BddAbove s) :
    ∃ x, IsLUB s x ∧ Tendsto ((↑) : s → α) atTop (𝓝 x) := by
  obtain ⟨hne, hd⟩ := (atTop_neBot_iff (α := s)).mp inferInstance
  obtain ⟨b, hb⟩ := hb
  let g : s → ℝ := fun x => rk (x : α)
  have hg : BddAbove (range g) := ⟨rk b, by rintro _ ⟨x, rfl⟩; exact rk_mono (hb x.prop)⟩
  have hc : Cauchy (map ((↑) : s → α) atTop) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε he => ?_⟩
    obtain ⟨x, hx⟩ := exists_lt_of_lt_ciSup (sub_lt_self (iSup g) (half_pos he))
    refine ⟨Metric.ball (x : α) (ε/2), ?_, fun y hy z hz => ?_⟩
    · rw [mem_map]
      filter_upwards [eventually_ge_atTop x] with y hxy
      change dist (y : α) x < ε / 2
      rw [dist_comm, dist_eq_rdist, rdist_of_le hxy]
      change g y - g x < _
      linarith [le_ciSup hg y]
    · exact (dist_triangle_right y z x).trans_lt (by
        simpa only [add_halves] using add_lt_add (Metric.mem_ball.mp hy) (Metric.mem_ball.mp hz))
  let a : s := hne.some
  have hmem : map ((↑) : s → α) atTop ≤ 𝓟 (Icc (a : α) b) := by
    rw [le_principal_iff, mem_map]
    filter_upwards [eventually_ge_atTop a] with y hy
    exact ⟨hy, hb y.prop⟩
  obtain ⟨x, -, hx⟩ := isComplete_Icc_rk _ _ _ hc hmem
  change Tendsto _ _ _ at hx
  refine ⟨x, ⟨?_, ?_⟩, hx⟩
  · intro y hy
    exact ge_of_tendsto hx (eventually_ge_atTop (⟨y, hy⟩ : s))
  · intro y hy
    exact le_of_tendsto hx (.of_forall fun z => hy z.prop)

variable (α) in
theorem RankMetric.supConvergenceClass [MetricSpace α] [RankMetric α] : SupConvergenceClass α where
  tendsto_coe_atTop_isLUB a s hs := by
    rcases eq_or_ne (atTop (α := s)) ⊥ with h|h
    · simp [h]
    · have : (atTop (α := s)).NeBot := ⟨h⟩
      obtain ⟨x,hx,ht⟩ := exists_lub_directed s ⟨a,hs.1⟩
      rw [hs.unique hx]
      exact ht

variable (α) in
theorem RankMetric.infConvergenceClass [MetricSpace α] [RankMetric α] : InfConvergenceClass α :=
  ⟨(RankMetric.supConvergenceClass αᵒᵈ).1⟩

theorem Ranked.exists_isLUB (s : Set α) (hs : s.Nonempty) (hb : BddAbove s) :
    ∃ x, IsLUB s x := by
  let := Ranked.metricSpace α
  let l := lowerBounds (upperBounds s)
  have sub : s ⊆ l := fun _ hx _ hy => hy hx
  have : Nonempty l := (hs.mono sub).to_subtype
  have : IsDirectedOrder l :=
    ⟨fun x y => ⟨⟨x.val ⊔ y.val, fun _ h => sup_le (x.prop h) (y.prop h)⟩, le_sup_left,
      le_sup_right⟩⟩
  obtain ⟨x,hx,-⟩ := exists_lub_directed l (show (upperBounds s).Nonempty from hb).bddAbove_lowerBounds
  exact ⟨x, fun _ hy => hx.1 (sub hy), fun _ hy => hx.2 (fun _ hz => hz hy)⟩

variable (α) in
/-- Promote to complete lattice preserving all lattice operations definitionally. -/
@[instance_reducible] def Ranked.completeLattice [BoundedOrder α] : CompleteLattice α :=
  have h : ∀ s : Set α, ∃ x, IsLUB s x := fun s => by
    rcases s.eq_empty_or_nonempty with rfl|hs
    · exact ⟨⊥, isLUB_empty⟩
    · exact Ranked.exists_isLUB s hs (OrderTop.bddAbove s)
  letI : SupSet α := ⟨fun s => (h s).choose⟩
  { ‹Lattice α›, ‹BoundedOrder α›, completeLatticeOfSup α fun s => (h s).choose_spec with }

variable (α) in
open scoped Classical in
/-- Promote to conditionally complete lattice preserving operations definitionally. -/
@[instance_reducible] def Ranked.conditionallyCompleteLattice [Nonempty α] :
    ConditionallyCompleteLattice α :=
  letI : SupSet α := ⟨fun s => if h : ∃ x, IsLUB s x then h.choose else Classical.ofNonempty⟩
  conditionallyCompleteLatticeOfLatticeOfsSup α fun s hb hs => by
    have h := Ranked.exists_isLUB s hs hb
    change IsLUB s (if h : ∃ x, IsLUB s x then h.choose else Classical.ofNonempty)
    rw [dite_eq_left h]
    exact h.choose_spec

end LUB

end OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.RankMetric
attribute [scoped instance low] orderClosedTopology topologicalLattice completeSpace
  supConvergenceClass infConvergenceClass
end OAI.NumberTheory.Langlands.RankMetric
