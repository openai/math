module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Approx

/-!
# Realization by approximability
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene

open SetTheory.Langlands

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac


private theorem cap {X : Type} [MetricSpace X] [CompleteSpace X] (x : ℕ → X) (u : ℕ → ℝ)
    (zero : Tendsto u atTop (𝓝 0)) (h : ∀ n m, dist (x n) (x m) ≤ u n + u m) :
    ∃ y, ∀ n, dist y (x n) ≤ u n := by
  have c : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro ε he
    obtain ⟨N,hN⟩ := eventually_atTop.mp (zero.eventually (gt_mem_nhds (half_pos he)))
    exact ⟨N, fun n hn m hm => (h n m).trans_lt
      ((add_lt_add (hN n hn) (hN m hm)).trans_eq (add_halves _))⟩
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete c
  refine ⟨y, fun n => ?_⟩
  rw [← zero_add (u n)]
  exact le_of_tendsto_of_tendsto' (hy.dist tendsto_const_nhds)
    (zero.add tendsto_const_nhds) fun m => h m n

variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {R : Arith} [R.NeutralTensor] {P : PrimePlaces R}
variable {D : R.wires.SubRightAct (TimeGroup G)}
variable {C : R.N} {L : ℝ} {t : Tape P L} {v : Sight P D}

variable (s : Scene t C v) (Z : Gate L) {A : R.N}

theorem seen_exists [R.Coherent] (e : Expr D A)
    (app : ∀ ε : ℝ, 0 < ε → ∃ a, s.δ Z e (ext a) < ε) :
    ∃ x, s.Seen Z e x := by
  obtain ⟨u, _, pos, zero⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose a ha using fun n => app _ (pos n)
  have seed : ∀ᶠ i in s.F, ∀ n m, dist (s.draw Z (a n) i) (s.draw Z (a m) i) ≤ u n + u m := by
    refine (SmallIndex.countable ℕ).eventually fun n =>
      (SmallIndex.countable ℕ).eventually fun m => ?_
    filter_upwards [s.seed_dist Z (a n) (a m)] with i d
    rw [d]
    exact (s.δ_triangle Z _ e _).trans
      (add_le_add ((s.δ_comm ..).trans_le (ha n).le) (ha m).le)
  obtain ⟨S, mem, all⟩ := eventually_iff_exists_mem.mp seed
  choose! y hy using fun i hi => cap (fun n => s.draw Z (a n) i) u zero (all i hi)
  refine ⟨y, fun ε he => ?_⟩
  obtain ⟨n,hn⟩ := (zero.eventually (gt_mem_nhds he)).exists
  exact ⟨a n, (ha n).trans hn, (eventually_mem_set.mpr mem).mono
    fun i hi => (hy i hi n).trans_lt hn⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene
