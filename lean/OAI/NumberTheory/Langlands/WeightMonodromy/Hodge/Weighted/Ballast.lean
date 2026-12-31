module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Manifest
import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Vault
import OAI.NumberTheory.Langlands.Cyclo

/-!
# Manifest via the vault and cyclotomic ballast
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted

open _root_.Filter GField

private lemma ballast (p : ℕ) [h : Fact p.Prime] (K₀ : GField) :
    ∀ᶠ m : ℕ in atTop, ∀ (K : GField) (hle : K₀ ≤ K),
      GField.cyclo (p ^ (5*m+1)) ≤ K → p ^ (4*m) ∣ (light p K).relE hle := by
  filter_upwards [eventually_ge_atTop (((light p K₀).ramIdx ℚ).factorization p)]
    with m hm K hle hc
  have hv : (light p K).p = ⟨p,h.out⟩ := K.p_visible ..
  have hr : p ^ (5*m) ∣ (light p K).ramIdx ℚ :=
    FinPlace.pow_dvd_ramIdx _ hv hc
  have hb : (light p K).below hle = light p K₀ := K.below_visible ..
  have hu := ((light p K).relE_pos hle).ne'
  rw [h.out.pow_dvd_iff_le_factorization (FinPlace.ramIdx_pos ..).ne',
    ← FinPlace.relE_mul _ hle, hb, Nat.factorization_mul hu (FinPlace.ramIdx_pos ..).ne',
    Finsupp.add_apply] at hr
  rw [h.out.pow_dvd_iff_le_factorization hu]
  omega

theorem manifest : Manifest := by
  intro p h c hf
  obtain ⟨bad,good⟩ := c.vault_bad hf
  obtain ⟨D,degree⟩ := c.vault_degree
  refine ⟨c.vault 1, insert ⟨p,h.out⟩ bad, ?_⟩
  filter_upwards [ballast p (c.vault 1), eventually_ge_atTop 6,
    (tendsto_pow_atTop_atTop_of_one_lt h.out.one_lt).eventually (eventually_ge_atTop (D*p))]
    with m ballast hm dp
  let V := c.vault (m^2)
  let C := GField.cyclo (p ^ (5*m+1))
  let K := V ⊔ C
  have hV : V ≤ K := le_sup_left
  have hK : c.vault 1 ≤ K := (c.vault_mono (by nlinarith only [hm])).trans hV
  refine ⟨K, ⟨hK, ?_, ?_, ballast K hK le_sup_right⟩,
    fun b hb => c.ofKey ((c.vault_mono hb).trans hV)⟩
  · intro q hq
    erw [Finset.mem_insert, not_or] at hq
    refine (unram_sup _ _).mpr ⟨good _ _ hq.2, FinPlace.unram_cyclo _ ?_⟩
    rw [FinPlace.p_ratEquiv_symm]
    exact fun hd => hq.1 (Subtype.ext
      ((Nat.prime_dvd_prime_iff_eq q.prop h.out).mp (q.prop.dvd_of_dvd_pow hd)))
  · have dC : C.d ≤ p ^ (m^2) := by
      unfold C
      rw [d_cyclo]
      exact (Nat.totient_le _).trans (Nat.pow_le_pow_right h.out.pos (by nlinarith only [hm]))
    calc
      _ ≤ V.d * C.d := LField.d_sup_le _ _
      _ ≤ D ^ (m^2) * p ^ (m^2) := Nat.mul_le_mul (degree _) dC
      _ ≤ _ := by
        rw [← mul_pow, pow_succ' m 2, pow_mul]
        exact Nat.pow_le_pow_left dp _

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted
