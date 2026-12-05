module
public import OAI.Yamabe.NormedInstances.Basic
public import OAI.Yamabe.Elliptic.LargeMassBase
public import OAI.Yamabe.Sobolev.Modes
import OAI.Yamabe.Sobolev.Multiplier

namespace OAI

/-!
# Inverting a constant-coefficient operator

An abstract criterion for uniform right inverses of a pencil acting diagonally
on Fourier modes.
-/

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe.Elliptic.LargeMass

open Sobolev Filter

variable {ι E V W X Y : Type} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {s t : ℝ}

omit [NormedSpace ℝ E] in
private theorem weight_bound (ht : t = s + 2) {C : ℝ}
    (n : ι → ℤ) (ξ : E) (hn : ‖n‖ ≤ ‖ξ‖)
    (B : V →L[ℝ] V) (h : ‖B‖ ≤ C / (1 + ‖ξ‖)^2) :
    frequencyWeight t n * ‖B‖ ≤ C * frequencyWeight s n := by
  rw [ht, frequencyWeight_add, mul_assoc, mul_comm C]
  refine mul_le_mul_of_nonneg_left ?_ (frequencyWeight_pos s n).le
  have he : frequencyWeight 2 n = (1 + ‖n‖)^2 := by rw [← one_add_one_eq_two, frequencyWeight_add, frequencyWeight_one, sq]
  rw [he]
  refine le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (add_nonneg zero_le_one (norm_nonneg n))
      (add_le_add le_rfl hn) 2) (norm_nonneg _)) ?_
  exact (le_div_iff₀' (pow_pos
    (add_pos_of_pos_of_nonneg one_pos (norm_nonneg ξ)) _)).mp h

/-- Criteria for uniform right inverses:
identify both levels with weighted Fourier modes, then give the action on single modes
in terms of a parameter-elliptic pair of symbols. -/
public theorem fourier_uniform [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
    (high : Modes ι V t ≃L[ℝ] X) (low : Modes ι V s ≃L[ℝ] Y)
    (ht : t = s + 2)
    (σ : E →L[ℝ] V →L[ℝ] W) (σ' : E →L[ℝ] W →L[ℝ] V)
    (hs : ∀ (r : ℝ) η, 0 ≤ r → (0 < r ∨ η ≠ 0) →
      ∀ v, r • v = σ' η (σ η v) → v = 0)
    (freq : (ι → ℤ) → E) (hf : ∀ n, ‖n‖ ≤ ‖freq n‖)
    (j L : X →L[ℝ] Y)
    (hd : ∀ (r : ℝ) n v, (r • j + L) (high (Modes.single n v)) =
      low (Modes.single n (r • v - σ' (freq n) (σ (freq n) v)))) :
    Uniform j L := by
  let e := high.toContinuousLinearMap
  let f := low.symm.toContinuousLinearMap
  obtain ⟨C, hC, hb⟩ := comp_inverse σ σ' hs
  refine ⟨‖e‖ * (C * ‖f‖), mul_nonneg (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)), ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
  choose B hB hB' using fun n => hb r hr (freq n)
  have hw : ∀ n, ‖B n‖ ≤ C * frequencyWeight (s - t) n := fun n =>
    Modes.le_frequencyWeight_sub_iff.mpr (weight_bound ht n (freq n) (hf n) _ (hB n))
  let H := Modes.diag B (s := s) (t := t) ⟨C, hw⟩
  have hH : ‖H‖ ≤ C := Modes.norm_diag_le B hw
  refine ⟨e.comp (H.comp f), ?_, ?_⟩
  · exact (e.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left
      ((H.opNorm_comp_le f).trans (mul_le_mul_of_nonneg_right hH (norm_nonneg _)))
      (norm_nonneg _))
  refine DFunLike.ext _ _ fun y => ?_
  let a := f y
  change (r • j + L) (e (H a)) = y
  suffices (r • j + L) (e (H a)) = low a from this.trans (low.apply_symm_apply y)
  apply HasSum.unique (((H a).hasSum_single.mapL e).mapL (r • j + L))
  change HasSum (fun n => (r • j + L) (high (Modes.single n ((H a).coef n)))) _
  simp only [hd, H, Modes.coef_diag, hB']
  exact a.hasSum_single.map low low.continuous

end Yamabe.Elliptic.LargeMass

end OAI
