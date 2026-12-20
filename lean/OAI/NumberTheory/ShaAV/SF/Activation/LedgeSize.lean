module

public import OAI.NumberTheory.ShaAV.SF.Activation.Ledge

/- Modified from ShaFiniteness.Activation.LedgeSize; see also credits in ShaFiniteness. -/

/-!
# The floor affects few jets
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets.WorkshopV

open OAI.NumberTheory.RankCircuits EC NSA ParamV OAI.NumberTheory.HeckeWeil.AR Op

variable {u : ParamV} {D : ActDataV u} {s : ℝ} (W : WorkshopV D s)

private lemma count_tail (j k N : ℕ) [NeZero N] :
    Nat.card {i : Fin j // ledgeBin N k i ≠ none} ≤ k := by
  have h (i : {i : Fin j // ledgeBin N k i ≠ none}) : j - i.val.val < k := by
    by_contra e
    exact i.property (by rw [ledgeBin, dif_neg e])
  refine le_trans (Nat.card_le_card_of_injective (fun i => (⟨_,h i⟩ : Fin k))
    (fun i i' e => Subtype.ext (Fin.ext ?_))) (Nat.card_fin k).le
  have : j - i.val.val = j - i'.val.val := Fin.mk.inj e
  omega

private lemma tail_rank (N : ℕ) [NeZero N] :
    (blocks (W.bins N) {i | i ≠ none} : D.script.R).rank ≤ 2 / u.L ^ 3 := by
  rw [bins, ← inflate_blocks, rank_inflate]
  refine ((rank_hasSt _).le (HasSt.of_std _)).mpr (.of_le ?_)
  have hj := (u.j_sized D.large W.pos none).lower
  have hk := (u.k_sized D.large W.pos).upper
  unfold blocks
  rw [rawRank_mask]
  standardize with hj hk

  rw [Nat.card_fin]
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr (count_tail _ _ N)) (by positivity)).trans ?_
  rw [ParamV.jScale] at hj ⊢
  money only [W.pos, hj, hk]

variable [FlagTheory.{1}] {S : Square D.script} (t : Tape S) [t.Register]

lemma dist_shelf (N : ℕ) [NeZero N] :
    dist (W.shelf t N) (anchor (-C0)) ≤ 1 / u.L := by
  classical
  let b := t.blocks (W.bins N)
  let I := {i : Option (Fin N) | i ≠ none}
  have tail : len (b.mask I) ≤ 2 / u.L ^ 3 := by
    unfold b
    rw [t.blocks_mask, t.len_act_range (rat_blocks ..) (pure_blocks ..)]
    exact W.tail_rank N
  apply le_of_sq_le_sq _ (by money)
  change dist (b.flag _) _ ^ 2 ≤ _
  rw [(b.fits_flag _).dist_sq (b.fits_anchor _)]
  refine le_trans (b := len (b.mask I) * (2 * C0)^2) ?_ (by money only [tail])
  rw [b.len_mask, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [b.restr_flag, restr_anchor, dist_anchor, mul_pow, Real.sq_sqrt rate_nonneg,
    rate_F, total_Iic]
  have he := ledge_bounds N i
  split
  · refine mul_le_mul_of_nonneg_left ?_ (len_nonneg _)
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (by constructor <;> linarith)) _
  · rename_i hi
    rw [not_not.mp hi, ledge]
    simp

end OAI.NumberTheory.ShaFiniteness.Jets.WorkshopV
