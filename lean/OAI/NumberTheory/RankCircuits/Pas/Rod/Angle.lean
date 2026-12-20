module
public import OAI.NumberTheory.RankCircuits.Pas.Radio.Triple
public import OAI.NumberTheory.RankCircuits.Pas.Recurrence.Rotor

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX Pas
set_option synthInstance.maxSize 4096

namespace Pas
open EC


lemma trace_phase {E : Model} {p : Nat.Primes} (h : E.Good p) :
    E.tr p / Real.sqrt p.val = 2 * Real.cos (E.θ p) := by
  have k : (E.tr p:ℝ)^2 ≤ (2*Real.sqrt p.val)^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    norm_num
    exact_mod_cast h.hasse
  have d : 0 < 2 * Real.sqrt (p.val:ℝ) := by have := p.prop.pos; positivity
  obtain ⟨m,n⟩ := abs_le.mp ((sq_le_sq.mp k).trans_eq (abs_of_pos d))
  rw [Model.θ,Real.cos_arccos
    ((le_div_iff₀ d).mpr (by simpa)) ((div_le_iff₀ d).mpr (by simpa))]
  ring


lemma phase_const {E : Env} {p : Nat.Primes} (hp : TestPrime E (std p)) :
    HasSt ((traceP E (std p):ℝˢ) / hsqrt (HPrime.num (std p))) (2 * Real.cos (E.θ p)) := by
  have e : (traceP E (std p):ℝˢ) / hsqrt (HPrime.num (std p)) = std (2 * Real.cos (E.θ p)) := by
    standardize with hp; exact trace_phase hp.good
  rw [e]; exact .of_std _

lemma trace_mean {E : Env} {p : HPrime} (hp : TestPrime E p) :
    |(traceP E p:ℝˢ) / hsqrt p.num| ≤ 2 := by
  standardize with hp
  push_cast
  rw [trace_phase hp.good, abs_mul]
  norm_num
  linarith [Real.abs_cos_le_one (E.θ p)]

lemma exists_phase {E : Env} {p : HPrime} (hp : TestPrime E p) :
    ∃ θ : ℝ, HasSt ((traceP E p:ℝˢ) / hsqrt p.num) (2 * Real.cos θ) := by
  let x := (traceP E p:ℝˢ) / hsqrt p.num
  have h : |x| ≤ 2 := trace_mean hp
  have k := has_sts (show x ≼ 1 by trop only [h])
  have l : |sts x| ≤ 2 := by shadow_part ℝˢ [k]; trop only [h]
  rw [abs_le] at l
  refine ⟨Real.arccos (sts x / 2), ?_⟩
  rw [Real.cos_arccos (by linarith) (by linarith),mul_div_cancel₀ _ (by norm_num)]
  exact k
