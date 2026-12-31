module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Input
public import Mathlib.NumberTheory.NumberField.Discriminant.Different

/-! Side condition on finite avoidance. -/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Split

open ArithmeticGeometry.Langlands

open _root_.NumberField Filter

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
  (V : ZpMatRep ℓ (AbsGal ℚ) ι)

/-- The finite set S may include ℓ and the ramified primes
of both V and a given finite extension. -/
lemma away (h : V.qpRep.FinitelyRamified) (F : Type*) [Field F] [NumberField F] :
    ∀ᶠ p : Nat.Primes in cofinite,
      p.val ≠ ℓ ∧ V.qpRep.UnramifiedAt (FinPlace.ratEquiv.symm p) ∧
        Algebra.IsUnramifiedIn (𝓞 F) (Ideal.span {(p.val : ℤ)}) := by
  have ht : Tendsto (fun p : Nat.Primes => p.val) cofinite atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact Subtype.val_injective.tendsto_cofinite
  filter_upwards [ht.eventually (eventually_gt_atTop ℓ),
    FinPlace.ratEquiv.symm.injective.tendsto_cofinite.eventually h,
    ht.eventually (eventually_gt_atTop (discr F).natAbs)] with p a b d
  refine ⟨a.ne', b, (not_dvd_discr_iff_isUnramifiedIn F (𝓞 F)
    (Nat.prime_iff_prime_int.mp p.property)).mp fun g => ?_⟩
  exact d.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero F))
    (Int.natCast_dvd.mp g))

end OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Split
