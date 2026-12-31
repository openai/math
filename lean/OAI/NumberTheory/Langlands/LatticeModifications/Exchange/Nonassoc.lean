module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Separation
public import OAI.NumberTheory.Langlands.Witt.Untilt
public import OAI.NumberTheory.Langlands.LatticeModifications.Normalization

import OAI.NumberTheory.Langlands.ValuationFraction

/-!
# Separation witnesses and untilt norms

Over complete fields a pair can be separated iff the tags are nonassociated.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange

open ArithmeticGeometry.Langlands

variable {p : ℕ} {K : Type} [Fact p.Prime] [NormedField K] [IsUltrametricDist K]
  [CharP K p] [PerfectRing K p]

open Tags _root_.OAI.NumberTheory.Langlands.Witt
open _root_.WittVector (teichmuller)

local notation "A" => WittVector p (unitBall K)
local notation "R" => Frame p K
local notation "ι" => algebraMap A R
local notation "L(" t ")" => -Real.log ‖t‖

variable {t : unitBall K} {s : ℝ} {γ α : Tag p K}

private lemma gap (h : γ.α ≠ α.α) : ∃ t : unitBall K, t ≠ 0 ∧ ‖t‖ < 1 := by
  obtain ⟨s, hs, ht⟩ := tags_difference γ α
  by_contra hc
  apply (sub_ne_zero.mpr h)
  refine WittVector.ext_digit (fun i => ?_)
  rw [WittVector.zero_digit]
  by_contra he
  apply hc
  have hd := mem_bracket.mp ht i
  have hb := pRad_strictAnti p (div_pos hs (log_prime_pos (p := p)))
  rw [pRad_zero] at hb
  exact ⟨_, he, lt_of_le_of_lt hd hb⟩

variable [CompleteSpace K]
open Untilt

lemma separates_eval_iff : Separates γ α t ↔ t ≠ 0 ∧ ‖t‖ ≤ ‖eval γ.primitive α.α‖ := by
  rw [← norm_eval_teichmuller γ.primitive, ← unitBall.dvd_iff_norm_le]
  constructor
  · rintro ⟨ne, h⟩
    obtain ⟨a, b, e⟩ := Ideal.mem_span_pair.mp h
    rw [← e, map_add, map_mul, eval_self, mul_zero, zero_add, map_mul]
    exact ⟨ne, dvd_mul_left ..⟩

  · rintro ⟨ne, b, e⟩
    obtain ⟨a, rfl⟩ := eval_surjective γ.primitive b
    rw [← map_mul, ← sub_eq_zero, ← map_sub, eval_eq_zero] at e
    obtain ⟨x, hx⟩ := e
    refine ⟨ne, Ideal.mem_span_pair.mpr ⟨x, a, ?_⟩⟩
    rw [mul_comm, ← hx, mul_comm a, sub_add_cancel]

lemma Separates.eval_ne (h : Separates γ α t) : eval γ.primitive α.α ≠ 0 :=
  norm_pos_iff.mp ((norm_pos_iff.mpr h.ne).trans_le (separates_eval_iff.mp h).2)

lemma Separates.not_dvd (h : Separates γ α t) : ¬ γ.α ∣ α.α :=
  (eval_eq_zero γ.primitive _).not.mp h.eval_ne

lemma Separates.not_assoc (h : Separates γ α t) : ¬ Associated γ.α α.α :=
  fun a => h.not_dvd a.dvd

theorem exists_separates (h : ¬ Associated γ.α α.α) : ∃ t, Separates γ α t := by
  have hd : ¬ γ.α ∣ α.α := fun d => h (assoc_of_dvd d)
  have he : 0 < ‖eval γ.primitive α.α‖ := norm_pos_iff.mpr ((eval_eq_zero ..).not.mpr hd)
  obtain ⟨t, ne, ht⟩ := gap (show γ.α ≠ α.α from fun e => hd (dvd_of_eq e))
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one he ht
  refine ⟨t^n, separates_eval_iff.mpr ⟨pow_ne_zero n ne, ?_⟩⟩
  rw [norm_pow]
  exact hn.le

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange
