module
public import OAI.NumberTheory.ShaAV.Metric.Slack

/-!
# Clearing adelic slack with an integer

Adapted from `ShaFiniteness.Green.Clear`.
-/

public section

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

namespace SAV

lemma Slack.clear (s : Slack) :
    ∃ a : ℕ, 0 < a ∧ ∀ {p : Nat.Primes} (e : ℂ ≃+* Cp p),
      (World.fin e).v (a : ℂ) * s (.fin e) ≤ 1 := by
  have h : {p : Nat.Primes | ¬ ∀ e : ℂ ≃+* Cp p, s (.fin e) = 1}.Finite := s.cofinite
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt s.bound (by norm_num : (1:ℝ)<2)
  let a := ∏ p ∈ h.toFinset, p.val ^ n
  refine ⟨a, Finset.prod_pos fun p _ => pow_pos p.property.pos _, fun {p} e => ?_⟩
  by_cases hp : ∀ e : ℂ ≃+* Cp p, s (.fin e) = 1
  · mist only [hp e]
  obtain ⟨b, hb⟩ : p.val ^ n ∣ a :=
    Finset.dvd_prod_of_mem _ (h.mem_toFinset.mpr hp)
  rw [hb, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, World.v_p, inv_pow]
  have hp' : (2:ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
  have hx := hn.trans_le (pow_le_pow_left₀ (by norm_num) hp' n)
  mist only [s.le_bound (.fin e), hx]

end SAV
