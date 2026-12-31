module

public import OAI.NumberTheory.Langlands.RankedRamp
import Mathlib.Tactic.Linarith

/-!
# Ramp levels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Filter Set Topology

variable {L : Type*} [CompleteLattice L]

namespace Score

variable {p q : ℝ → L}

theorem ramp_nonneg (p : ℝ → L) : 0 ≤ ramp p := by
  intro x
  rw [zero_def, ge_constant]
  split
  · rw [(ramp p).ge_eq_iInf_gt]
    exact le_iInf₂ fun t ht => by rw [gt_ramp, ite_eq_left (by linarith)]
  · exact bot_le

theorem gt_ramp_one (p : ℝ → L) : (ramp p).gt 1 = ⊥ := by
  simp [gt_ramp]

theorem ramp_range (p : ℝ → L) : (ramp p).InRange 0 1 := by
  refine ⟨ramp_nonneg p, fun x => ?_⟩
  rw [ge_constant]
  split
  · exact le_top
  · rw [← gt_ramp_one p]
    exact (ramp p).ge_le_gt (by linarith)

theorem ramp_bounded (p : ℝ → L) : (ramp p).Bounded :=
  ⟨_, _, ramp_range p⟩

theorem ramp_mono (h : ∀ ⦃t⦄, t ∈ Ico (0:ℝ) 1 → p t ≤ q t) : ramp p ≤ ramp q := by
  refine le_iff_gt.mpr fun x => ?_
  rw [gt_ramp, gt_ramp]
  split
  · exact le_rfl
  · exact iSup₂_mono fun t ht => h ⟨ht.1, lt_of_lt_of_le ht.2 (by linarith)⟩

theorem ramp_congr (h : EqOn p q (Ico 0 1)) : ramp p = ramp q :=
  le_antisymm (ramp_mono fun _ ht => (h ht).le) (ramp_mono fun _ ht => (h ht).ge)

theorem ramp_sup [Ranked L] [CutOK L] (p q : ℝ → L) :
    ramp (p ⊔ q) = ramp p ⊔ ramp q := by
  refine ext_gt fun x => ?_
  rw [gt_ramp, gt_sup, gt_ramp, gt_ramp]
  split
  · exact (sup_idem _).symm
  · simp only [Pi.sup_apply, iSup_sup_eq]

end Score

namespace IsRamp

variable [Ranked L] {p : ℝ → L} {m : ℝ}

theorem rk_one (h : IsRamp p m) : rk (p 1) = m := by
  rw [h.rk_eq ⟨zero_le_one, le_rfl⟩, mul_one]

variable [CutOK L]

theorem zero (h : IsRamp p m) : p 0 = ⊥ := by
  refine (eq_of_le_of_rk_ge bot_le ?_).symm
  rw [rk_bot, h.rk_eq ⟨le_rfl, zero_le_one⟩, mul_zero]

theorem nonneg (h : IsRamp p m) : 0 ≤ m :=
  h.rk_one ▸ rk_nonneg _

theorem gt (h : IsRamp p m) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (Score.ramp p).gt (1-t) = p t := by
  rcases ht.1.eq_or_lt with rfl|ht0
  · rw [sub_zero, Score.gt_ramp_one, h.zero]
  rw [Score.gt_ramp, ite_eq_right (sub_nonneg.mpr ht.2).not_gt, sub_sub_cancel]
  refine eq_of_le_of_rk_ge (iSup₂_le fun s hs => ?_) ?_
  · exact h.mono ⟨hs.1, hs.2.le.trans ht.2⟩ ht hs.2.le
  · rw [h.rk_eq ht]
    have lim : Tendsto (fun s => m*s) (𝓝[<] t) (𝓝 (m*t)) :=
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).const_mul m
    refine le_of_tendsto lim ?_
    filter_upwards [Ioo_mem_nhdsLT ht0] with s hs
    rw [← h.rk_eq ⟨hs.1.le, hs.2.le.trans ht.2⟩]
    exact rk_mono (le_iSup₂ (f := fun s (_ : s ∈ Ico 0 t) => p s) s ⟨hs.1.le,hs.2⟩)

theorem ge (h : IsRamp p m) {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    (Score.ramp p).ge (1-t) = p t := by
  rw [← h.gt ⟨ht.1, ht.2.le⟩]
  refine (eq_of_le_of_rk_ge ((Score.ramp p).gt_le_ge _) ?_).symm
  rw [h.gt ⟨ht.1, ht.2.le⟩, h.rk_eq ⟨ht.1, ht.2.le⟩]
  have lim : Tendsto (fun s => m*s) (𝓝[>] t) (𝓝 (m*t)) :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).const_mul m
  refine ge_of_tendsto lim ?_
  filter_upwards [Ioo_mem_nhdsGT ht.2] with s hs
  have hs' : s ∈ Icc (0:ℝ) 1 := ⟨ht.1.trans hs.1.le, hs.2.le⟩
  rw [← h.rk_eq hs', ← h.gt hs']
  exact rk_mono ((Score.ramp p).ge_le_gt (sub_lt_sub_left hs.1 _))

end IsRamp

end OAI.NumberTheory.Langlands
