module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Scale
public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Physics

/-!
# The hourglass scan

Combine the one-cell rank/loss readings into fastest-swap estimates.
Under physics, projection augmentations of insertion losses for a
bank sum with the usual copy numbers.  The bead rate itself is the
beaded-cell normalizer, so the added terms are paid for exactly on
these weights (without multiplying the tolerance by the belt size).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass

open Supply Vacuum Dust

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

private theorem sum_bound {n : ℕ} (hn : 0 < n) {f : Fin n → ℝ} {t : ℝ}
    (h : ∀ i, n * f i ≤ t) : ∑ i, f i ≤ t := by
  have : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  apply le_of_mul_le_mul_left _ this
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _i : Fin n, t := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp

private theorem pay {W r c n f : ℝ} (hW : 0 ≤ W) (hr : 0 < r)
    (hc : 0 ≤ c) (hn : 0 < n) (hf : f ≤ c * r) :
    n * (↑⌊W / (n * r)⌋₊ * f) ≤ c * W := by
  have hnr : 0 < n * r := mul_pos hn hr
  set k := ⌊W / (n * r)⌋₊
  have hk : (k : ℝ) * (n * r) ≤ W :=
    (le_div_iff₀ hnr).mp (Nat.floor_le (div_nonneg hW hnr.le))
  calc
    _ ≤ n * (k * (c * r)) := by gcongr
    _ = c * (k * (n * r)) := by ring
    _ ≤ _ := by gcongr

theorem Crown.proved [Rim] [Bracing] [Balance] [Physics] : Crown where
  scan {N _ S d T R w r c vol ε v} hε st := by
    intro b β χ A M cas
    have frame := Rim.frame st.legible cas
    have fit := Bracing.fit st.legible cas
    have hn := Rim.pos cas.belt
    have he : 0 < ε / 16 := by positivity
    have he' : 3 * (ε / 16) ≤ ε := by linarith only [hε]
    have cost : ε / 16 * r.rate χ + 6 * (ε / 16) * r.rate χ ≤ ε * r.rate χ := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith only [hε]) (r.pos χ).le

    have s := Balance.read he st fit.start_piece
    have t := Balance.read he st fit.wide_piece
    have a := fun j => Balance.read he st (fit.beaded_piece j)

    refine ⟨hn, ?_, ?_, ?_, fun j => le_trans (a j).rank he', ?_, ?_⟩
    · refine (sum_bound hn ?_).trans
        (mul_le_mul_of_nonneg_right (show ε / 16 ≤ ε by linarith only [hε]) (r.pos χ).le)
      intro j
      have slot : (b.bead j).slot = χ.slot := by
        unfold Badge.slot
        rw [(a j).col, s.col]
      have gap := st.gap (a j).in_tray s.in_tray slot (fit.lag j)
      rwa [← cas.belt.count] at gap
    · unfold Sized
      rw [← fit.width]
      exact le_trans s.rank he'
    · unfold Sized
      rw [← fit.width]
      exact le_trans t.rank he'
    -- Ordinary insertion along both increment types passes
    -- to retained cells, with controlled projection losses.
    · intro E P p h k u hu
      refine (Physics.single st.installation frame.left rfl frame.fits ?_
        p h k u hu).trans ((add_le_add le_rfl s.loss).trans cost)
      rw [← s.unit]
      exact st.single fit.single.left fit.single.right
        frame.left.base.disj fit.single.lag t.up fit.single.balanced
    · intro E P p h k u hu
      refine (Physics.row st.installation frame.right (fun _ => rfl) frame.fits
        (n := b.copies r χ) ?_ p h k u hu).trans ((add_le_add le_rfl ?_).trans cost)
      · have copies : b.copies r χ = fun j =>
              r.copies (wide S d b A M).A (beaded S d b β A j).A b.n := by
          funext j
          unfold Belt.copies RateCard.copies
          rw [t.unit, (a j).unit]
        rw [← t.unit, copies]
        intro E' P' p'
        exact st.bank cas.belt.count fit.bank t.up fit.balanced (P := P') p'
      · apply sum_bound hn
        intro j
        exact pay (r.pos χ).le (r.pos _) (by positivity) (Nat.cast_pos.mpr hn) (a j).loss

end OAI.NumberTheory.Langlands.LatticeModifications.Hourglass
