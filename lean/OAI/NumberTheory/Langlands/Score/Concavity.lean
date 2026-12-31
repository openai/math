module

public import OAI.NumberTheory.Langlands.Score.PairLayer

/-!
# Superadditivity of pairing

This proof via restriction uses no geodesic/CAT theory. Thus we can derive
metric inequalities as consequences. Compare P1 flags geometry; P7.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Score

open MeasureTheory

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  (F G : Score L)

/-- Restriction to an initial interval. -/
theorem add_slice_le_slice_add (x : L) :
    F.slice (bot_le (a := x)) + G.slice bot_le ≤ (F + G).slice bot_le := by
  refine le_iff_gt.mpr fun t => ?_
  rw [gt_add, gt_slice]
  refine iSup₂_le fun p hp => ?_
  rw [ge_slice, ge_slice, RankIcc.le_def]
  simp only [RankIcc.val_inf, RankIcc.val_cut, sup_bot_eq]
  refine le_inf ?_ (inf_le_left.trans inf_le_right)
  rw [gt_add]
  exact le_iSup₂_of_le p hp (inf_le_inf inf_le_left inf_le_left)

/-- Quotient by an initial interval. -/
theorem slice_add_le_add_slice (x : L) :
    (F + G).slice (le_top (a := x)) ≤ F.slice le_top + G.slice le_top := by
  refine le_iff_gt.mpr fun t => ?_
  rw [gt_slice, RankIcc.le_def, RankIcc.val_cut, inf_top_eq]
  refine sup_le ?_ (RankIcc.lower _)
  rw [gt_add]
  refine iSup₂_le fun p hp => ?_
  have h : (F.slice (le_top (a := x))).ge p.1 ⊓ (G.slice le_top).ge p.2 ≤
      (F.slice le_top + G.slice le_top).gt t := by
    rw [gt_add]
    exact le_iSup₂_of_le p hp le_rfl
  simp only [RankIcc.le_def, ge_slice, RankIcc.val_inf, RankIcc.val_cut, inf_top_eq] at h
  exact le_trans (inf_le_inf le_sup_left le_sup_left) h

variable {F G} {H : Score L}

theorem pair_ind_add_le (hf : F.L1) (hg : G.L1) (x : L) :
    F.pair (ind x) + G.pair (ind x) ≤ (F + G).pair (ind x) := by
  rw [pair_ind_eq_mean, pair_ind_eq_mean, pair_ind_eq_mean, ← mean_add (hf.slice _) (hg.slice _)]
  exact mean_monotone ((hf.slice _).add (hg.slice _)) ((hf.add hg).slice _)
    (add_slice_le_slice_add F G x)

/-- Superadditivity of pairing in the first flag. -/
theorem pair_add_le (hf : F.L2) (hg : G.L2) (hh : H.L2) :
    F.pair H + G.pair H ≤ (F + G).pair H := by
  obtain ⟨i,fi⟩ := hf.pair_by_layer hh
  obtain ⟨j,fj⟩ := hg.pair_by_layer hh
  obtain ⟨k,fk⟩ := (hf.add' hg).pair_by_layer hh
  rw [fi, fj, fk, ← integral_add i j]
  apply integral_mono (i.add j) k
  intro t
  change F.pairLayer H t + G.pairLayer H t ≤ (F + G).pairLayer H t
  unfold pairLayer
  rw [sub_add_sub_comm, mean_add hf.l1 hg.l1, ite_add_ite, add_zero]
  exact sub_le_sub_right (pair_ind_add_le hf.l1 hg.l1 _) _

/-- CAT comparison. -/
theorem d2_sq_combo_le (hf : F.L2) (hg : G.L2) (hh : H.L2)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (F.scale a + G.scale b).d2 H ^ 2 ≤
      a * F.d2 H ^ 2 + b * G.d2 H ^ 2 - a * b * F.d2 G ^ 2 := by
  have i := hf.scale' a
  have j := hg.scale' b
  rw [d2_sq (i.add' j) hh, d2_sq hf hh, d2_sq hg hh, d2_sq hf hg]
  have h := pair_add_le i j hh
  apply le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left h zero_le_two) _)
  rw [add_pair_self i j]
  simp only [scale_pair _ _ ha, pair_scale _ _ ha, scale_pair _ _ hb, pair_scale _ _ hb]
  have : b = 1 - a := by linarith
  rw [this]
  exact le_of_eq (by ring)

private theorem triangle_aux {x y z : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b → a+b=1 →
      0 ≤ a * x^2 + b * y^2 - a*b*z^2) :
    z ≤ x + y := by
  have hxy := add_pos hx hy
  have h' := h (y / (x+y)) (x / (x+y))
    (div_nonneg hy.le hxy.le) (div_nonneg hx.le hxy.le)
    (by rw [← add_div, add_comm y, div_self hxy.ne'])
  field_simp at h'
  have hsq : z^2 ≤ (x+y)^2 := by
    apply (mul_le_mul_iff_right₀ (mul_pos hx hy)).mp
    linarith
  exact le_of_sq_le_sq hsq hxy.le

theorem d2_triangle (hf : F.L2) (hg : G.L2) (hh : H.L2) :
    F.d2 H ≤ F.d2 G + G.d2 H := by
  rcases (F.d2_nonneg G).eq_or_lt with h|h
  · rw [eq_of_d2_eq_zero hf hg h.symm, d2_self, zero_add]
  rcases (G.d2_nonneg H).eq_or_lt with h'|h'
  · rw [eq_of_d2_eq_zero hg hh h'.symm, d2_self, add_zero]
  apply triangle_aux h h'
  intro a b ha hb hab
  rw [G.d2_comm H]
  exact (sq_nonneg _).trans (d2_sq_combo_le hf hh hg ha hb hab)

end OAI.NumberTheory.Langlands.Score
