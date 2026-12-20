module

public import OAI.NumberTheory.ShaAV.Seed.Ram.Enlarge
import OAI.NumberTheory.ShaAV.Seed.Auxiliary.Pads
import OAI.NumberTheory.HeckeWeil.Money
import OAI.NumberTheory.ShaFiniteness.Pad.Global

/-!
# Choosing the coefficient field

We enlarge the base to a field with enough residue representatives
at every prime where we request control of the different. Also
account for the cost of later approximations to local sections.
-/

public section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits Real Filter

namespace SAV.Auxiliary

attribute [local instance] pads

theorem prepField (F : Amb) [NumberField F] (S : Finset Nat.Primes) (a r : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : Nat.Primes) (m : ℕ), p.val ≤ m →
      ∃ (V : Amb) (_ : NumberField V), F ≤ V ∧
        adelicCost V ≤ C * (1 + log m)^2 ∧
        (∑ q ∈ insert p S, (r : ℝ) * log q.val) ≤ C * (1 + log m)^2 ∧
        ∀ q ∈ insert p S, ResidueWide V q (m^a) ∧ ∀ e : Pad q, localDiff V e ≤ C := by
  obtain ⟨E,hE,enlarge⟩ := enlargeResidue F S
  obtain ⟨D,hD⟩ := fixed_localDiff_bound F
  let s := ∑ q ∈ S, (r : ℝ) * log q.val
  obtain ⟨B,hB,hE',hD',ha,hr,hs⟩ :=
    ((eventually_ge_atTop (100 : ℝ)).and
      ((eventually_ge_atTop E).and ((eventually_ge_atTop D).and
        ((eventually_ge_atTop (a : ℝ)).and ((eventually_ge_atTop (r : ℝ)).and
          (eventually_ge_atTop s)))))).exists
  refine ⟨B^10, by money only [hB], fun p m hm => ?_⟩
  have hp := p.property.two_le
  obtain ⟨V,hV,hFV,_,hcost,hwide⟩ := enlarge (m^a) (pow_pos (by omega) _) p
  refine ⟨V,hV,hFV,?_,?_,?_⟩
  · rw [Nat.cast_pow, log_pow] at hcost
    money only [hcost,hB,hE,hE',ha,hp,hm]
  · have hs' : ∑ q ∈ S, (r : ℝ) * log q.val ≤ B := hs
    by_cases hpS : p ∈ S
    · rw [Finset.insert_eq_of_mem hpS]
      money only [hs',hB,hp,hm]
    · rw [Finset.sum_insert hpS]
      money only [hs',hB,hp,hm,hr]
  · intro q hq
    refine ⟨(hwide q hq).2, fun e => ?_⟩
    rw [(hwide q hq).1]
    money only [hD q e,hD',hB]

end SAV.Auxiliary
