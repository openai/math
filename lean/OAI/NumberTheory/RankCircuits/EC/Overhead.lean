module
import OAI.NumberTheory.RankCircuits.Mist.Rules
public import OAI.NumberTheory.RankCircuits.EC.Job
public import OAI.NumberTheory.RankCircuits.Place.API

/-!
# Number field overhead for EC jobs
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Job

open Real Module

variable {E : Env} (J : Job E)

lemma degree_log : log (finrank ℚ J.K) ≤ (J.k:ℝ)^4 := by
  have c := E.C_pos
  have r : 0 < E.ℓ := E.ell.prop.pos
  refine (log_le_log (by exact_mod_cast Module.finrank_pos) (Nat.cast_le.mpr
    (Nat.le_of_dvd (by positivity) J.degree))).trans ?_
  push_cast
  rw [log_mul (by positivity) (by positivity),log_pow,Nat.cast_mul]
  have t := log_le_self (show 0 ≤ (E.C:ℝ) by positivity)
  have m : J.k * (E.C:ℝ) * log E.ℓ ≤ (J.k:ℝ)^3 := by
    mist only [J.large,J.ell_le_k,log_le_self (show 0 ≤ (E.ℓ:ℝ) by positivity)]
  mist only [t,m,J.large,J.k_large,(E.C:ℝ)-(J.k:ℝ)^3,2*(J.k:ℝ)^3-(J.k:ℝ)^4]

variable [PlaceAPI]

lemma clean_unram {p : Nat.Primes} (clean : p ∉ E.bad) : Unram J.K p := by
  obtain ⟨e⟩ := (inferInstance : Nonempty (ℂ ≃+* Cp p))
  exact (PlaceAPI.unram_iff (e.toRingHom.comp J.incl)).mpr (J.unr clean _)

lemma rdLog_bound : rdLog J.K ≤ (J.k:ℝ)^5 := by
  refine (PlaceAPI.rdLog_le _ E.bad (fun _ ↦ J.clean_unram)).trans ?_
  have b : E.bad.card ≤ E.C := by have := E.C_dom; omega
  have s : (∑ p ∈ E.bad, log p.val) ≤ (J.k:ℝ)^2 := by
    refine (Finset.sum_le_card_nsmul _ _ (J.k:ℝ)
      (fun p hp ↦ (log_le_self (by positivity)).trans (by exact_mod_cast (E.bad_le _ hp).trans J.large))).trans ?_
    rw [nsmul_eq_mul]
    mist only [b,J.large]
  mist only [s,J.degree_log,J.k_large,(J.k:ℝ)^2-(J.k:ℝ)^4,2*(J.k:ℝ)^4-(J.k:ℝ)^5]

lemma adelicCost_bound : adelicCost J.K ≤ (J.k:ℝ)^12 := by
  unfold adelicCost
  have t : 0 ≤ log (finrank ℚ J.K) := log_nonneg (by
    exact_mod_cast show 1 ≤ finrank ℚ J.K from Module.finrank_pos)
  have u : 1 + log (finrank ℚ J.K) ≤ 2*(J.k:ℝ)^4 := by
    mist only [J.k_large,J.degree_log,1-(J.k:ℝ)^4]
  have e : 100 * (1 + log (finrank ℚ J.K))^2 ≤ (J.k:ℝ)^11 := by
    mist only [J.k_large,u,t]
  mist only [J.rdLog_bound,e,J.k_large,(J.k:ℝ)^5-(J.k:ℝ)^11,2*(J.k:ℝ)^11-(J.k:ℝ)^12]

end OAI.NumberTheory.RankCircuits.EC.Job
