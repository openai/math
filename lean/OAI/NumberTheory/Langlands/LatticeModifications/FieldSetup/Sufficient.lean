module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Resolution
import OAI.NumberTheory.Langlands.LFieldNormal
import OAI.NumberTheory.Langlands.LocalClosureEmbeddings
import OAI.NumberTheory.Langlands.PadicLocalField
import Mathlib.Data.Nat.Prime.Infinite

/-!
# Availability of parameters: donor and scope
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Filter

variable {F : Type} [Field F] [NumberField F] (S : FieldSetup F)

private lemma large_prime (n : ℕ) :
    ∀ᶠ p : Nat.Primes in cofinite, n < p.val :=
  Nat.Primes.coe_nat_injective.tendsto_cofinite.eventually (by
    rw [Nat.cofinite_eq_atTop]; exact eventually_gt_atTop _)

private lemma avoids_discr (E : Type) [Field E] [NumberField E] :
    ∀ᶠ p : Nat.Primes in cofinite, ¬ (p.val : ℤ) ∣ NumberField.discr E := by
  filter_upwards [large_prime (NumberField.discr E).natAbs] with p hp h
  exact hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr (NumberField.discr_ne_zero _))
    (Int.natAbs_dvd_natAbs.mpr h))

set_option backward.isDefEq.respectTransparency.types false in
/-- At an individual donor satisfying the numerical scope conditions (in
particular one may have set the auxiliary cap to the full log period). -/
theorem scope_of_donor (p : Nat.Primes) (h₀ : 5 < p.val) (hb : ¬ p.val ∣ S.conductor)
    (hf : ¬ (p.val : ℤ) ∣ NumberField.discr F)
    (he : ¬ (p.val : ℤ) ∣ NumberField.discr S.E)
    (hc : S.clock.auxCap.val ≤ Real.log p.val)
    (τ : S.E →ₐ[ℚ] QpBar p) :
    ∃ l : S.Scope p, l.τ = τ := by
  obtain ⟨v, hv, g, hg, ht⟩ := FinPlace.exists_extend_bar τ.toRingHom
  refine ⟨⟨⟨v, by simpa using hv⟩, τ, fun x => ?_,
    h₀, hb, hf, he, hc⟩, rfl⟩
  exact (congrArg (‖·‖) (ht x)).symm.trans
    ((hg.norm_map_of_map_zero (map_zero g) _).trans (Place.norm_algebraMap _ _))

theorem scopes_every_embedding :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ τ : S.E →ₐ[ℚ] QpBar p, ∃ l : S.Scope p, l.τ = τ := by
  obtain ⟨M, hM⟩ := exists_nat_gt (Real.exp S.clock.auxCap.val)
  filter_upwards [large_prime 5, large_prime S.conductor, avoids_discr F, avoids_discr S.E,
    large_prime M] with p h₀ hb hf he hc
  exact S.scope_of_donor p h₀ (fun h ↦ hb.not_ge (Nat.le_of_dvd S.hb h)) hf he
    ((Real.le_log_iff_exp_le (by exact_mod_cast p.prop.pos)).mpr
      (hM.le.trans (by exact_mod_cast hc.le)))

theorem scopes :
    ∀ᶠ p : Nat.Primes in cofinite, Nonempty (S.Scope p) :=
  S.scopes_every_embedding.mono fun _ h => (h IsAlgClosed.lift).nonempty

lemma strongs :
    ∀ᶠ p : Nat.Primes in cofinite, S.Strong p :=
  large_prime _

theorem split_exists (F : Type) [Field F] [NumberField F] :
    ∃ E : GField, Nonempty (F →ₐ[ℚ] E) := by
  let j : F →+* AlgClosure ℚ := (IsAlgClosed.lift (R := ℚ)).toRingHom
  exact ⟨_, ⟨(LField.mapEmb (LField.ofEmb j).le_normal).toRatAlgHom⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
