module

public import OAI.NumberTheory.Langlands.OC.Mat.MinorBound
public import OAI.NumberTheory.Langlands.OC.SmithDiag
public import OAI.NumberTheory.Langlands.OC.RodsBounds
import OAI.NumberTheory.Langlands.OC.Space.SpaceRank

/-!
Smith lengths differ from width times rank by a bounded amount.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC


variable {s : Scale} {F : LField} {v : Place F} [IsUltrametricDist v.Comp]
  {X Y : Space s} {M : Mat X Y F}

variable (f : ∀ i, SmithFactors (M.atPlace v i))
open Real

set_option backward.isDefEq.respectTransparency.types false in
theorem smith_tendsto_rank :
    Tendsto (fun i ↦ ((M i).rank : ℝ) / (s.K i : ℝ) ^ X.grade) s.U (𝓝 (smithSpace f).rank) := by
  apply (smithSpace f).tendsto_rank.congr' (Eventually.of_forall fun i ↦ ?_)
  have h : (M.atPlace v i).rank = (M i).rank := rank_embed_ultra _ _
  simp [smithSpace, ← (f i).rank, h]

private theorem smith_lower (h : M.Admissible) :
    ∃ C : ℝ, ∀ᶠ i in s.U, -C * (f i).r ≤ ∑ j, log ‖(f i).d j‖ / s.K i := by
  obtain ⟨C,b⟩ := h.minor_bound v
  refine ⟨C,?_⟩
  filter_upwards [b] with i bi
  let x := ((M i).submatrix (f i).S.piv (f i).T.piv).det
  have e : algebraMap F v.Comp x = ∏ j, (f i).d j := by
    rw [RingHom.map_det]
    exact (f i).det _
  have hn : x ≠ 0 := by
    rw [← map_ne_zero (algebraMap F v.Comp),e]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ (f i).nz j
  have t : -C * (f i).r ≤ log (v.abv x) / s.K i :=
    bi _ (by rw [← (f i).rank]; exact Matrix.rank_le_card_width _) _ _ hn
  rw [← v.norm_algebraMap, e, norm_prod, log_prod, Finset.sum_div] at t
  · exact t
  · exact fun j _ ↦ norm_ne_zero_iff.mpr ((f i).nz j)

theorem smith_bounds (h : M.Admissible) (h0 : (M.atPlace v).AtMost 0) :
    ∃ C : ℝ, ∀ w : ℝ, 0 ≤ w → ∀ x : ℝ, Tendsto (Rods.size (smithRods f) w) s.U (𝓝 x) →
      (w - C) * (smithSpace f).rank ≤ x ∧ x ≤ w * (smithSpace f).rank := by
  obtain ⟨C,b⟩ := smith_lower f h
  refine ⟨C,fun w hw x hx ↦ ⟨?_,?_⟩⟩
  · apply le_of_tendsto_of_tendsto ((smithSpace f).tendsto_rank.const_mul (w-C)) hx
    filter_upwards [b] with i bi
    unfold Rods.size
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    change (w - C) * Fintype.card (Fin (f i).r) ≤ ∑ j, reach w (s.K i) ‖(f i).d j‖
    calc
      _ ≤ ∑ j, (w + log ‖(f i).d j‖ / s.K i) := by
        rw [Finset.sum_add_distrib]
        simp
        linarith
      _ ≤ _ := Finset.sum_le_sum fun j _ ↦ by simp [reach, (f i).nz]
  · have hi : (Rods.diag (smithRods f)).AtMost (w-w) := by
      obtain ⟨a,b,ha,hb,e⟩ := (stdDiag_smith f).back
      rw [e]
      simpa using ha.seq (h0.seq hb)
    obtain ⟨hx',_,h⟩ := Rods.size_bounds hw (.zero _ _) hi
    exact (tendsto_nhds_unique hx hx').trans_le h

end OAI.NumberTheory.Langlands.OC
