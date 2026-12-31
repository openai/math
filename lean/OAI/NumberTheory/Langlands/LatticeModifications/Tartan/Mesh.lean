module

public import OAI.NumberTheory.Langlands.Jordan.Subdivision
import Mathlib.Topology.Metrizable.Urysohn

/-! Nested shrinking partitions on masks (cf. transport:100). -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Tartan

open Filter Topology Set MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

section
variable [TopologicalSpace X] {Ω : Jordan μ}

/-- Partition sequence of nested cells with mesh tending to zero. No lower
bound, comparability or positivity of cell volumes. The topology formulation
avoids choosing a metric on offsets; see `mesh_iff`. -/
structure Mesh (π : ℕ → Finpartition Ω) : Prop where
  nested : Antitone π
  small (V : X → Set X) : (∀ x, V x ∈ 𝓝 x) →
    ∀ᶠ n in atTop, ∀ a ∈ (π n).parts, ∃ x, ↑a ⊆ V x

theorem Mesh.localizes [T1Space X] {π : ℕ → Finpartition Ω} (h : Mesh π)
    {x : X} {s : Set X} (hs : s ∈ 𝓝 x) :
    ∀ᶠ n in atTop, ∀ a ∈ (π n).parts, x ∈ a → ↑a ⊆ s := by
  classical
  let V (y : X) := if y = x then s else {x}ᶜ
  have v (y) : V y ∈ 𝓝 y := by
    unfold V
    split
    · rwa [‹y = x›]
    · exact isClosed_singleton.isOpen_compl.mem_nhds (by simpa)
  filter_upwards [h.small V v] with n hn a ha hx
  obtain ⟨y, hy⟩ := hn a ha
  unfold V at hy
  split at hy
  · exact hy
  · exact (hy hx rfl).elim

end

private theorem short {X : Type*} [MetricSpace X] {a : Set X} {ε : ℝ} {z}
    (h : a ⊆ Metric.ball z (ε / 2)) (x) (hx : x ∈ a) (y) (hy : y ∈ a) :
    dist x y < ε := by
  refine (dist_triangle x z y).trans_lt ?_
  rw [dist_comm z]
  exact (add_lt_add (Metric.mem_ball.mp (h hx)) (Metric.mem_ball.mp (h hy))).trans_eq
    (add_halves _)

/-- Ordinary mesh → 0 criterion with any compatible metric. -/
theorem mesh_iff [MetricSpace X] {Ω : Jordan μ} (π : ℕ → Finpartition Ω) :
    Mesh π ↔ Antitone π ∧
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ a ∈ (π n).parts, ∀ x ∈ a, ∀ y ∈ a, dist x y < ε := by
  constructor
  · intro h
    refine ⟨h.nested, fun ε hε => ?_⟩
    filter_upwards [h.small _ fun _ => Metric.ball_mem_nhds _ (half_pos hε)] with n hn a ha
    obtain ⟨_, hz⟩ := hn a ha
    exact short hz
  · rintro ⟨hm, h⟩
    refine ⟨hm, fun V v => ?_⟩
    obtain ⟨δ, hδ, cover⟩ := lebesgue_number_lemma_of_metric Ω.isJordan.compact
      (fun x => isOpen_interior (s := V x))
      (fun x _ => mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (v x)⟩)
    filter_upwards [h δ hδ] with n hn a ha
    obtain ⟨x, hx⟩ := Jordan.nonempty.mpr ((π n).ne_bot ha)
    obtain ⟨i, hi⟩ := cover x (subset_closure ((π n).le ha hx))
    exact ⟨i, fun y hy => interior_subset (hi (hn a ha y hy x hx))⟩

open TopologicalSpace

/-- A nested mesh on every mask (including masks with isolated or null parts). -/
theorem mesh_exists [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [OpensMeasurableSpace X] [SFinite μ]
    (Ω : Jordan μ) : ∃ π : ℕ → Finpartition Ω, Mesh π := by
  let := metrizableSpaceMetric X
  obtain ⟨u, -, up, ut⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have step (n) (p : Finpartition Ω) :
      ∃ q ≤ p, ∀ a ∈ q.parts, ∀ x ∈ a, ∀ y ∈ a, dist x y < u n := by
    apply Filter.Eventually.exists (f := atBot)
    filter_upwards [eventually_le_atBot p, Jordan.eventually_small Ω _
      (fun _ _ => Metric.ball_mem_nhds _ (half_pos (up n)))] with q qp qsmall
    refine ⟨qp, fun a ha => ?_⟩
    obtain ⟨_, -, hz⟩ := qsmall a ha
    exact short (subset_closure.trans hz)
  choose f hf using step
  let π := Nat.rec (motive := fun _ => Finpartition Ω) Classical.ofNonempty (fun n => f (n + 1))
  refine ⟨π, (mesh_iff _).mpr ⟨antitone_nat_of_succ_le fun n => (hf _ _).1, fun ε hε => ?_⟩⟩
  filter_upwards [eventually_ne_atTop 0, ut.eventually (gt_mem_nhds hε)] with n hn hu
  cases n with
  | zero => contradiction
  | succ n =>
    exact fun a ha x hx y hy => ((hf (n + 1) (π n)).2 a ha x hx y hy).trans hu

end OAI.NumberTheory.Langlands.LatticeModifications.Tartan
