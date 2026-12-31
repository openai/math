module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Fits
public import OAI.NumberTheory.Langlands.RankedRamp
import Mathlib.Tactic.Linarith

/-!
# Length calibration of digit arms
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet
open Thick Set

section
variable {D : ℝ} {μ : Digits}

lemma total_const_smul (t : ℝ) (ν : Digits) :
    Digits.total (t • ν) = t * ν.total := by
  rw [Digits.total, Finsupp.sum_smul_index (fun _ => rfl)]
  exact (Finset.mul_sum ..).symm

theorem FitsCut.interpolate (h : FitsCut D μ) {d : ℝ} (hle : rest D μ ≤ d) (hd : d ≤ D) :
    ∃ ν, FitsCut D ν ∧ ν ≤ μ ∧ rest D ν = d := by
  rcases hle.eq_or_lt with e | hl
  · exact ⟨_, h, le_rfl, e⟩
  have hdiff : D - d < μ.total := sub_lt_comm.mp hl
  have ht : 0 < μ.total := lt_of_le_of_lt (sub_nonneg.mpr hd) hdiff
  let t := (D-d) / μ.total
  have ht₀ : 0 ≤ t := div_nonneg (sub_nonneg.mpr hd) ht.le
  have ht₁ : t ≤ 1 := (div_le_one ht).mpr hdiff.le
  have hn : 0 ≤ t • μ := fun q => mul_nonneg ht₀ (h.nonneg q)
  have hm : t • μ ≤ μ := fun q => mul_le_of_le_one_left (h.nonneg q) ht₁
  refine ⟨_, h.mono hn hm, hm, ?_⟩
  rw [rest,total_const_smul, div_mul_cancel₀ _ ht.ne', sub_sub_cancel]

end

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  (d D : ℝ) (f : Nat.Primes → ℝ → L)

def pack (δ : Digits) : L := δ.support.sup (fun q => f q (δ q))

structure Meter : Prop where
  nonneg : 0 ≤ D
  mass : rk (⊤ : L) = d * D
  mono (q) : Monotone (f q)
  len (q w) : rk (f q w) = d * max (min D w) 0
  len_pack {δ : Digits} (h : 0 ≤ δ) : rk (pack f δ) = d * max (min D δ.total) 0

namespace Meter

variable {d D f} (h : Meter d D f)
include h

lemma low (q) {w} (hw : w ≤ 0) : f q w = ⊥ := by
  refine (eq_of_le_of_rk_ge bot_le ?_).symm
  rw [rk_bot,h.len,max_eq_right ((min_le_right ..).trans hw),mul_zero]

omit [CutOK L] in
lemma high (q) {w} (hw : D ≤ w) : f q w = ⊤ := by
  refine eq_of_le_of_rk_ge le_top ?_
  rw [h.mass,h.len,min_eq_left hw,max_eq_left h.nonneg]

lemma le_pack (δ : Digits) (q) : f q (δ q) ≤ pack f δ := by
  by_cases hq : q ∈ δ.support
  · exact Finset.le_sup (f := fun q => f q (δ q)) hq
  rw [Finsupp.notMem_support_iff.mp hq, h.low q le_rfl]
  exact bot_le

lemma pack_iSup (δ : Digits) : pack f δ = ⨆ q, f q (δ q) :=
  le_antisymm (Finset.sup_le fun q _ => le_iSup (fun q => f q (δ q)) q) (iSup_le (h.le_pack _))

lemma pack_mono : Monotone (pack f) := by
  intro x y he
  rw [h.pack_iSup,h.pack_iSup]
  exact iSup_mono (fun q => h.mono q (he q))

lemma pack_sup (δ μ : Digits) : pack f (δ ⊔ μ) = pack f δ ⊔ pack f μ := by
  rw [h.pack_iSup,h.pack_iSup,h.pack_iSup, ← iSup_sup_eq]
  simp only [Finsupp.sup_apply]
  exact iSup_congr fun q => (h.mono q).map_sup _ _

lemma pack_single (q w) : pack f (.single q w) = f q w := by
  rw [h.pack_iSup]
  refine le_antisymm (iSup_le fun r => ?_) (le_iSup_of_le q (by simp))
  by_cases e : r = q
  · simp [e]
  · rw [Finsupp.single_eq_of_ne e,h.low _ le_rfl]
    exact bot_le

omit [CutOK L] in
lemma ramp (q) {w} (hw : w ∈ Icc 0 D) :
    IsRamp (fun t => f q (t*w)) (d*w) := by
  constructor
  · exact fun _ _ _ _ e => h.mono q (mul_le_mul_of_nonneg_right e hw.1)
  · intro t ht
    rw [h.len, min_eq_right ((mul_le_of_le_one_left hw.1 ht.2).trans hw.2),
      max_eq_left (mul_nonneg ht.1 hw.1)]
    ring

lemma ramp_pack {δ} (hδ : FitsCut D δ) :
    IsRamp (fun t => pack f (t • δ)) (d*δ.total) := by
  constructor
  · intro _ _ _ _ e
    exact h.pack_mono (fun q => mul_le_mul_of_nonneg_right e (hδ.nonneg q))
  · intro t ht
    have hd := Digits.total_nonneg hδ.nonneg
    have hs : 0 ≤ t • δ := fun q => mul_nonneg ht.1 (hδ.nonneg q)
    rw [h.len_pack hs,total_const_smul,
      min_eq_right ((mul_le_of_le_one_left hd ht.2).trans hδ.le),
      max_eq_left (mul_nonneg ht.1 hd)]
    ring

lemma complement {δ} (hδ : FitsCut D δ) :
    ∃ q, IsCompl (pack f δ) (f q (rest D δ)) := by
  obtain ⟨q,hq⟩ := Infinite.exists_notMem_finset δ.support
  replace hq := Finsupp.notMem_support_iff.mp hq
  use q
  have bs : rk (pack f δ ⊔ f q (rest D δ)) = d*D := by
    rw [← h.pack_single, ← h.pack_sup, h.len_pack (le_sup_of_le_left hδ.nonneg),
      Digits.total_sup_single hδ.nonneg,hq,sub_zero,max_eq_left hδ.rest_nonneg,
      add_comm,rest_total,min_self,max_eq_left h.nonneg]
  refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr (eq_of_le_of_rk_ge le_top (by rw [bs,h.mass]))⟩
  have e := rk_sup_add_rk_inf (pack f δ) (f q (rest D δ))
  rw [bs,h.len_pack hδ.nonneg,min_eq_right hδ.le,
    max_eq_left (Digits.total_nonneg hδ.nonneg),
    h.len,min_eq_right hδ.rest_le,max_eq_left hδ.rest_nonneg,
    ← mul_add,add_comm δ.total, rest_total] at e
  exact (eq_of_le_of_rk_ge bot_le (by rw [rk_bot]; linarith only [e])).symm

lemma clip_span (q w) : f q (max (min D w) 0) = f q w := by
  rcases le_total D w with hw|hw
  · rw [min_eq_left hw,max_eq_left h.nonneg,h.high _ hw, h.high _ le_rfl]
  rw [min_eq_right hw]
  rcases le_total 0 w with hw|hw
  · rw [max_eq_left hw]
  · rw [max_eq_right hw,h.low _ hw,h.low _ le_rfl]

lemma complement_one (q w) : ∃ v, IsCompl (f q w) v := by
  rw [← h.clip_span q w,← h.pack_single]
  obtain ⟨_,hc⟩ := h.complement (FitsCut.single q (le_max_right ..)
    (max_le (min_le_left D w) h.nonneg))
  exact ⟨_,hc⟩

end Meter
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet
