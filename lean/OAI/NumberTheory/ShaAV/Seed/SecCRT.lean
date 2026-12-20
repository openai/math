module

public import OAI.NumberTheory.ShaAV.Seed.SecRound
public import OAI.NumberTheory.ShaAV.Twist.AV
public import OAI.NumberTheory.ShaAV.Metric.Transport
import OAI.NumberTheory.ShaAV.Polar.Size

/-!
# Rounding on a twist
-/

@[expose] public section
noncomputable section

namespace SAV

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Real Module

lemma AV.log_finrank_sec_le (X : AV) [X.Standard] (n l : ℕ) :
    log (finrank ℂ (X.sec n l)) ≤ Fintype.card X.ι * log ((n : ℝ)^2 * l + 1) := by
  rw [X.finrank_sec]
  rcases Nat.eq_zero_or_pos (finrank ℂ (X.forms (n ^ 2 * l))) with hz|hp
  · rw [hz, Nat.cast_zero, log_zero]
    exact mul_nonneg (by positivity) (log_nonneg (le_add_of_nonneg_left (by positivity)))
  · rw [← log_pow]
    apply log_le_log (by exact_mod_cast hp)
    exact_mod_cast X.finrank_forms_le (n ^ 2 * l)

variable {X : AV} [X.Standard] [X.Algebraic] [MetricKit]

lemma AV.Stable.meter_transport {g : AutC} (hg : X.Stable g) {w v : World}
    (h : ∀ z, w.v (g z) = v.v z) (n l : ℕ) (x : X) :
    X.meter n l w (X.act g x) = X.meter n l v x := by
  rw [AV.meter, AV.meter, ← hg.act_nsmul, hg.weight_transport h]

namespace Twist

variable {F : Amb} {d : X.Defined F} (T : Twist (X.auto d)) {n l : ℕ}

lemma meter_transport (hk : T.Killed n) (l : ℕ) (g : fixer F) {w v : World}
    (h : ∀ z, w.v (g.val z) = v.v z) (x : X) :
    X.meter n l w (T.act g x) = X.meter n l v x := by
  have hg := d g.property
  rw [← hg.meter_transport h, AV.meter, AV.meter, T.act_apply, smul_add, hk, zero_add]
  rfl

lemma secCRT {K : Amb} [NumberField K] {B : ℝ}
    (hFK : F ≤ K) (hk : T.Killed n)
    (hs : X.sec n l ≤ Submodule.span ℂ {f | X.SmallSec n l T.actAll K B f})
    (S : Finset Nat.Primes) (prec : Nat.Primes → ℕ)
    (t : ∀ p : Nat.Primes, Pad p → X → ℂ)
    (ht : ∀ p ∈ S, ∀ e, IsRep K e → X.Target n l T.actAll K e (t p e)) :
    ∃ f, X.SmallSec n l T.actAll K
      (B + log (finrank ℂ (X.sec n l)) + adelicCost K + ∑ p ∈ S, prec p * log p.val) f ∧
      ∀ p ∈ S, ∀ e, IsRep K e → ∀ x,
        X.fee n l (.fin e) (f - t p e) x ≤ (p.val : ℝ)⁻¹ ^ prec p := by
  have hm (g : AutC) (hg : Fixes g K) (w v : World) (h : ∀ z, v.v (g z) = w.v z) (x : X) :
      X.meter n l v (T.actAll g x) = X.meter n l w x := by
    rw [T.actAll_eq (hg.mono hFK)]
    exact T.meter_transport hk l _ h _
  obtain ⟨f,hf,h⟩ := AV.round hm _ hs (fun _ h => h) S prec t ht
  refine ⟨f,hf, fun p hp e he x => ?_⟩
  rw [← mul_one ((p.val : ℝ)⁻¹ ^ prec p)]
  exact h p hp e he x zero_le_one (fun _ hb => AV.SmallSec.fin hb e x)

end Twist
end SAV
