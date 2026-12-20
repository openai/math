module
public import OAI.NumberTheory.ShaFiniteness.Green.Height

/-!
# Clearing the slack with a fixed integer
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter


lemma clear_slack (E : Geo) :
    ∃ a : ℕ, 0 < a ∧ ∀ (p : Nat.Primes) (e : ℂ ≃+* Cp p),
      (World.fin e).v (a : ℂ) * E.slack (.fin e) ≤ 1 := by
  have h : {p | ¬E.Good p}.Finite := cofinite_good E
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (max 2 (E.Cgeo : ℝ)) (by norm_num : (1:ℝ)<2)
  let a := ∏ p ∈ h.toFinset, p.val ^ n
  refine ⟨a,Finset.prod_pos fun p _ => pow_pos p.property.pos _,fun p e => ?_⟩
  by_cases hp : E.Good p
  · mist only [E.slack_good e hp]
  obtain ⟨b,hb⟩ : p.val ^ n ∣ a :=
    Finset.dvd_prod_of_mem _ (h.mem_toFinset.mpr hp)
  rw [hb,Nat.cast_mul,Nat.cast_pow,map_mul,map_pow,World.v_p]
  have hp' : (2:ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
  have hx := hn.trans_le (pow_le_pow_left₀ (by norm_num) hp' n)
  rw [inv_pow]
  mist only [E.slack_max (.fin e),hx]

end OAI.NumberTheory.ShaFiniteness
