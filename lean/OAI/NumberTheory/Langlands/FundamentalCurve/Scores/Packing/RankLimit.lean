module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.PlayBasic

/-!
# Limits in rank
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Scores
open Shadow Filter Topology

variable {G : Ground} {A : Arena G} {k W : Type} [Field k] {P : Pool W}
  {d : Model k P} (s : Scores A d.R) [s.Play d]

namespace Packing

variable {f : ℕ → d.R} {x : d.R}
  (hl : Tendsto (fun n => s.rank (f n - x)) atTop (𝓝 0))
include hl

theorem ball (y : d.R) (r : ℝ) (h : ∀ᶠ n in atTop, s.rank (y-f n) ≤ r) :
    s.rank (y-x) ≤ r := by
  have ht := hl.const_add r
  rw [add_zero] at ht
  refine ge_of_tendsto ht ?_
  filter_upwards [h] with n hn
  have hh := s.rank_add (y-f n) (f n-x)
  rw [sub_add_sub_cancel] at hh
  exact hh.trans (add_le_add hn le_rfl)

theorem commute (y : d.R) (h : ∀ n, Commute (f n) y) : Commute x y := by
  refine sub_eq_zero.mp (s.rank_eq_zero.mp (le_antisymm ?_ (s.rank_nonneg _)))
  have ht := hl.add hl
  rw [add_zero] at ht
  refine ge_of_tendsto ht (Eventually.of_forall (fun n => ?_))
  have he : x*y-y*x = (x-f n)*y + y*(f n-x) := by
    rw [sub_mul, mul_sub, (h n).eq, sub_add_sub_cancel]
  rw [he]
  refine (s.rank_add ..).trans (add_le_add ((s.mul.rank_left ..).trans ?_) (s.mul.rank_right ..))
  rw [← neg_sub, s.rank_neg]

end Packing
end OAI.NumberTheory.Langlands.FundamentalCurve.Scores
