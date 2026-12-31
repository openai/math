module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scroll.Window

/-!
# Moving correlation leaves
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scroll

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac


variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {B : Base} [B.R.NeutralTensor]
variable {D : B.R.wires.SubRightAct (TimeGroup G)}

variable {C : B.R.N} (s : Stage B D C)
variable {γ : ReturnGerm B.P}
variable (t : ℝ) (q : Chart D γ) (b : ℝ) (A : B.R.N)

variable {A} [GermAPI] {Y : NC A}

theorem moving_rank (h : Member D A Y) (k : G) :
    rk (q.atWin b A (turn D A (kLift k) Y)) =
      rk (q.atWin b (A ⊗ₒ C) (s.corr t A Y)) := by
  rw [q.rank _ (h.move _), h.rk_turn, q.rank _ (s.mem_corr _ h), s.rank_corr _ h]

theorem moving (h : Member D A Y) :
    Micro (row s t q b A) (fun k => q.atWin b A (turn D A (kLift k) Y))
      (q.atWin b (A ⊗ₒ C) (s.corr t A Y)) := by
  have m : 0 ≤ max b 0 := le_max_right ..
  constructor
  · refine continuous_iff_continuousAt.mpr fun k =>
      Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [near s.cover A Y k (div_pos he (show 0 < max b 0 + 1 by linarith))]
      with u hu
    rw [q.metric _ (h.move _) (h.move _)]
    refine (mul_le_mul_of_nonneg_left hu m).trans_lt ?_
    rw [← mul_div_assoc, div_lt_iff₀ (by linarith)]
    linarith
  intro k ε he
  have pos : 0 < max b 0 + 1 := by linarith
  refine ⟨_, near s.cover A Y k (div_pos he pos), fun E e sub => ?_⟩
  let U := s.film (tauBack t) E
  have hu : Member D C U := s.film_mem ..
  unfold row mask
  rw [← q.rect _ (h.move _) hu,
    q.loss _ ((h.move _).tile_mem hu) (s.mem_corr _ h)]
  refine le_trans (mul_le_mul_of_nonneg_left ((gap_anti_right
    (show s.strip t A Y E ≤ _ from inf_le_left) _).trans
      ((gap_le_rdist ..).trans ((rdist_comm ..).trans_le
        (s.error t h e k (fun _ g => sub g))))) m) ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (vol_nonneg _)
  rw [← mul_div_assoc, div_le_iff₀ pos]
  linarith

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scroll
