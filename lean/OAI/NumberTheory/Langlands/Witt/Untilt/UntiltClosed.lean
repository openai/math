module

public import OAI.NumberTheory.Langlands.Witt.Untilt
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import OAI.NumberTheory.Langlands.UntiltLift
import OAI.NumberTheory.Langlands.Witt.Adic
import OAI.ArithmeticGeometry.Langlands.RootCriterion
import OAI.NumberTheory.Langlands.ValuationFraction

/-!
# Untilting preserves algebraic closedness

By the approximate-root criterion, applied using the common quotient mod p.
We also show in this case that every element of the untilt unit ball is
a Teichmüller evaluation.
-/

namespace OAI.NumberTheory.Langlands.Witt.Untilt

open ArithmeticGeometry.Langlands

open _root_.WittVector

variable {p : ℕ} [Fact p.Prime]
variable {K : Type} [NormedField K] [IsUltrametricDist K]
  [CharP K p] [PerfectRing K p] [CompleteSpace K]

local notation "A" => WittVector p (unitBall K)
variable {ξ : WittVector p (unitBall K)} (hξ : Primitive ξ)

public instance [IsAlgClosed K] : IsAlgClosed (Untilt hξ) := by
  by_cases h0 : ξ.coeff 0 = 0
  · exact IsAlgClosed.of_ringEquiv K _ (baseEquiv hξ h0).symm
  apply RootCriterion.Approx.isAlgClosed _ (norm_p_lt_one hξ)
  · intro n
    rw [norm_p]
    obtain ⟨x,hx,hx',hx''⟩ := RootCriterion.dense_bound (ξ.coeff 0).val
      (show 0 < ‖ξ.coeff 0‖ from norm_pos_iff.mpr h0) hξ.1 n
    let a : unitBall K := ⟨x,hx'.le⟩
    let b := eval hξ (teichmuller p a)
    have : ‖b.val‖ = ‖x‖ := norm_eval_teichmuller hξ a
    exact ⟨b, by rw [this]; exact ⟨hx,hx',hx''⟩⟩
  · refine RootCriterion.approx_of_quotient (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
      (modP (eval hξ)) (modP_surjective _ (eval_surjective hξ)) (norm_p_lt_one hξ) ?_
    intro x
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, unitBall.dvd_iff_norm_le]
    exact id

private lemma modP_eval_eq (a b) :
    modP (eval hξ) a = modP (eval hξ) b ↔ ‖a-b‖ ≤ ‖(p : Untilt hξ)‖ := by
  rw [← sub_eq_zero, ← map_sub, modP_eq_zero, unitBall.dvd_iff_norm_le,
    norm_eval_teichmuller]
  rfl

open Filter Topology

private lemma exists_limit {E : Type} [MetricSpace E] [IsUltrametricDist E] [CompleteSpace E]
    (r : ℕ → ℝ) (hr : Antitone r) (hr' : Tendsto r atTop (𝓝 0))
    (u : ℕ → E) (hu : ∀ n, dist (u (n+1)) (u n) ≤ r n) :
    ∃ x, ∀ n, dist x (u n) ≤ r n := by
  have b {m n : ℕ} (h : m ≤ n) : dist (u n) (u m) ≤ r m := by
    induction n, h using Nat.le_induction with
    | base => rw [dist_self]; exact dist_nonneg.trans (hu m)
    | succ n h ih =>
      exact (dist_triangle_max _ (u n) _).trans (max_le ((hu n).trans (hr h)) ih)
  have hc : CauchySeq u := Metric.cauchySeq_iff'.mpr fun ε hε => by
    obtain ⟨m,hm⟩ := (hr'.eventually (gt_mem_nhds hε)).exists
    exact ⟨m,fun _ h => (b h).trans_lt hm⟩
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨x, fun n => le_of_tendsto (hx.dist tendsto_const_nhds)
    ((eventually_ge_atTop n).mono fun _ h => b h)⟩

public theorem exists_eval_of_pow_compat (y : ℕ → unitBall (Untilt hξ))
    (hy : ∀ n, y (n+1)^p = y n) :
    ∃ x, eval hξ (teichmuller p x) = y 0 := by
  have hp := (Fact.out : p.Prime)
  let q := Ideal.Quotient.mk (Ideal.span {(p : unitBall (Untilt hξ))})
  choose a ha using fun n => modP_surjective _ (eval_surjective hξ) (q (y n))
  let r := ‖(p : Untilt hξ)‖
  have hr : r < 1 := norm_p_lt_one hξ
  have hr0 : 0 ≤ r := norm_nonneg _
  have hu (n) :
      dist (a (n+1) ^ p ^ (n+1)) (a n ^ p ^ n) ≤ r ^ p ^ n := by
    rw [pow_succ', pow_mul, dist_eq_norm, ← sub_pow_char_pow, norm_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    unfold r
    rw [← modP_eval_eq, map_pow, ha, ha, ← map_pow, hy]
  obtain ⟨x,hx⟩ := exists_limit (fun n => r ^ p ^ n)
    (fun _ _ h => pow_le_pow_of_le_one hr0 hr.le (pow_le_pow_right₀ hp.one_lt.le h))
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr).comp
      (tendsto_pow_atTop_atTop_of_one_lt hp.one_lt))
    (fun n => a n ^ p ^ n) hu
  have y0 (n) : y n ^ p ^ n = y 0 := by
    induction n with
    | zero => rw [pow_zero,pow_one]
    | succ n ih => rw [pow_succ',pow_mul,hy,ih]
  refine ⟨x, ?_⟩
  rw [← sub_eq_zero]
  by_contra he
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr he) hr
  obtain ⟨b,hb⟩ := (iterateFrobeniusEquiv (unitBall K) p n).surjective x
  change b ^ p ^ n = x at hb
  have hb' : modP (eval hξ) b = modP (eval hξ) (a n) := by
    rw [modP_eval_eq]
    apply le_of_pow_le_pow_left₀ (pow_ne_zero n hp.ne_zero) (norm_nonneg _)
    rw [← norm_pow, sub_pow_char_pow, hb, ← dist_eq_norm]
    exact hx n
  rw [ha, modP_apply] at hb'
  unfold q at hb'
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at hb'
  have hd := dvd_sub_pow_of_dvd_sub hb' n
  rw [← map_pow, ← map_pow, hb, y0, unitBall.dvd_iff_norm_le, norm_pow] at hd
  exact hn.not_ge (hd.trans (pow_le_pow_of_le_one hr0 hr.le n.le_succ))

variable [IsAlgClosed K]

private lemma exists_pow (y : unitBall (Untilt hξ)) : ∃ x : unitBall (Untilt hξ), x ^ p = y := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq y.val hp.pos
  refine ⟨⟨x, ?_⟩, Subtype.ext hx⟩
  rw [mem_unitBall]
  apply le_of_pow_le_pow_left₀ hp.ne_zero zero_le_one
  rw [one_pow, ← norm_pow, hx]
  exact y.prop

public theorem exists_eval_teichmuller (y : unitBall (Untilt hξ)) :
    ∃ x, eval hξ (WittVector.teichmuller p x) = y := by
  choose f hf using exists_pow hξ
  exact exists_eval_of_pow_compat hξ (fun n => f^[n] y)
    (fun n => by rw [Function.iterate_succ_apply', hf])

include hξ in
public theorem exists_dvd_sub_teichmuller (y : WittVector p (unitBall K)) :
    ∃ x, ξ ∣ y - WittVector.teichmuller p x := by
  obtain ⟨x,hx⟩ := exists_eval_teichmuller hξ (eval hξ y)
  exact ⟨x, by rw [← eval_eq_zero hξ, map_sub, hx, sub_self]⟩

end OAI.NumberTheory.Langlands.Witt.Untilt
