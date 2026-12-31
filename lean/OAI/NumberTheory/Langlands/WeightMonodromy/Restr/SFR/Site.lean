module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Grain
import OAI.NumberTheory.Langlands.StepProfile.Fold

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR

open scoped Ac

variable {A Y : Type} {s : Site A Y} {J K : Band Y}

namespace Site

theorem Fits.down (hK : s.Fits K) (h : J ≤ K) : s.Fits J :=
  (Band.span_mono h).trans hK

theorem Fits.le_period (h : s.Fits J) : J ≤ s.period J.left :=
  J.le_hull.trans (Band.Ico_mono le_rfl (sub_le_iff_le_add'.mp h))

namespace Regular
variable (h : s.Regular)
include h

theorem pos : 0 < s.L := (Real.log_pos (by norm_num : (1:ℝ)<2)).trans_le h.long

theorem ν_pos (J : Band Y) : 0 < s.ν J := mul_pos (Real.exp_pos _) h.pos

theorem fits [Nonempty Y] (c) : s.Fits (s.period c) := by
  have lt := lt_add_of_pos_right c h.pos
  rw [Fits, Band.span, period, Band.left_Ico lt, Band.right_Ico lt]
  exact le_of_eq (add_sub_cancel_left ..)

theorem one (c) : s.Sheet (fun _ : Unit => s.period c) := by
  refine ⟨fun _ => 1, fun _ => Or.inr rfl, fun t g => ?_⟩
  obtain ⟨i, hi⟩ := (existsUnique_add_zsmul_mem_Ico h.pos t c).exists
  rw [zsmul_eq_mul] at hi
  rw [Fintype.sum_unique, ← StepProfile.fold_period _ _ _ _ _ i,
    StepProfile.fold_of_short _ h.pos _ ((s.period c).support_profile_le _) hi]
  simp [period, hi]

theorem mass_period [Finite Y] [Nonempty Y] (w c) :
    mass w (s.period c) = w*s.L := by
  rw [mass, period, Band.mass_Ico, add_sub_cancel_left, max_eq_left h.pos.le]
  have : (0:ℝ) < Nat.card Y := by exact_mod_cast Nat.card_pos
  field_simp


end Regular
end Site

namespace Narrow

variable {S M : ℝ}

theorem short (h : Narrow J S M) : J.span ≤ Real.log (5/4) := by
  by_cases he : J = ⊥
  · rw [he, Band.span_bot]
    exact Real.log_nonneg (by norm_num)
  have hi := Band.right_le he h.support
  have lo := Band.le_left he h.support
  rw [show 5*S/4 = 5/4*S by ring, Real.log_mul (by norm_num) h.radius.ne'] at lo
  unfold Band.span
  linarith

theorem fits (h : Narrow J S M) (r : s.Regular) : s.Fits J :=
  h.short.trans ((Real.log_le_log (by norm_num) (by norm_num)).trans r.long)

end Narrow

variable [Finite Y]

theorem mass_sup (h : Disjoint J K) (w) : mass w (J ⊔ K) = mass w J + mass w K := by
  rw [mass, mass, mass, Band.mass_sup h, add_div, mul_add]

theorem mass_cover {ι : Type} [Fintype ι] (J : ι → Band Y)
    (disj : Pairwise fun i j => Disjoint (J i) (J j)) (w) :
    mass w (Finset.univ.sup J) = ∑ i, mass w (J i) := by
  simp only [mass, ← Finset.mul_sum, ← Finset.sum_div]
  rw [Band.mass_finset_sup (fun _ _ _ _ ne => disj ne)]

theorem cost_cover {ι : Type} [Fintype ι] (J : ι → Band Y)
    (disj : Pairwise fun i j => Disjoint (J i) (J j)) (w) :
    cost w (Finset.univ.sup J) = ∑ i, cost w (J i) := by
  simp only [cost, ← Finset.mul_sum, ← Finset.sum_div]
  rw [Band.cost_finset_sup (fun _ _ _ _ ne => disj ne)]

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR
