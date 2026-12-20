module

public import Mathlib.RingTheory.MvPowerSeries.Substitution

/-!
# Propagation of formal coefficients

We need support information for operators on formal series -- ordinary
comparison uses triangularity in every variable, while Fekete comparison
uses triangularity in a two-component weight. We express such information
as tracking a given relation: every nonzero output coefficient has some
related nonzero input coefficient.
-/

@[expose] public section

open Finsupp MvPowerSeries

namespace SAV.MX.Path

variable {σ R : Type*} [CommRing R]

/-- Linear endomorphisms of series. -/
abbrev Op (σ R : Type*) [CommRing R] := Module.End R (MvPowerSeries σ R)

/-- Nonzero coefficients propagate only according to the relation. -/
def Tracks (r : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop) (T : Op σ R) : Prop :=
  ∀ f d, coeff d (T f) ≠ 0 → ∃ e, coeff e f ≠ 0 ∧ r e d

namespace Tracks

variable {r : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop} {T U : Op σ R}

lemma monomial (h : Tracks r T) {d e : σ →₀ ℕ}
    (hne : coeff d (T (monomial e 1)) ≠ 0) : r e d := by
  obtain ⟨e', hm, hr⟩ := h _ _ hne
  rwa [eq_of_coeff_monomial_ne_zero hm] at hr

lemma comp (tr : ∀ ⦃a b c⦄, r a b → r b c → r a c) (h : Tracks r T) (k : Tracks r U) :
    Tracks r (T.comp U) := by
  intro f d hne
  obtain ⟨e, he, hed⟩ := h _ _ hne
  obtain ⟨c, hc, hce⟩ := k _ _ he
  exact ⟨c, hc, tr hce hed⟩

private lemma split_mul {f g : MvPowerSeries σ R} {d : σ →₀ ℕ}
    (hne : coeff d (f * g) ≠ 0) :
    ∃ a b, a + b = d ∧ coeff a f ≠ 0 ∧ coeff b g ≠ 0 := by
  classical
  rw [coeff_mul] at hne
  obtain ⟨⟨a,b⟩, hh, hab⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact ⟨a, b, Finset.mem_antidiagonal.mp hh,
    left_ne_zero_of_mul hab, right_ne_zero_of_mul hab⟩

lemma mulLeft (u : MvPowerSeries σ R) : Tracks (· ≤ ·) (LinearMap.mulLeft R u) := by
  intro f d h
  obtain ⟨a, b, rfl, _, hb⟩ := split_mul h
  exact ⟨b, hb, le_add_self⟩

lemma subst {a : σ → MvPowerSeries σ R} (ha : HasSubst a)
    (h0 : r 0 0)
    (hadd : ∀ {e e' d d'}, r e d → r e' d' → r (e+e') (d+d'))
    (hat : ∀ i d, coeff d (a i) ≠ 0 → r (single i 1) d) :
    Tracks r (substAlgHom ha).toLinearMap := by
  classical
  intro f d hd
  rw [AlgHom.toLinearMap_apply, substAlgHom_apply, coeff_subst ha] at hd
  contrapose! hd
  apply finsum_eq_zero_of_forall_eq_zero
  intro e
  by_contra h
  apply hd e (left_ne_zero_of_mul h)
  have he := right_ne_zero_of_mul h
  clear f hd h
  induction e using (measure degree).wf.induction generalizing d with
  | h e ih =>
    by_cases hz : e = 0
    · subst e
      by_cases hd : d = 0
      · simpa [hd]
      simp [coeff_one, hd] at he
    obtain ⟨i, hi⟩ := e.support_nonempty_iff.mpr hz
    obtain ⟨e', rfl⟩ := exists_add_of_le
      (single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (mem_support_iff.mp hi)))
    simp only [prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add ..),
      prod_single_index, pow_zero, pow_one] at he
    obtain ⟨d₁,d₂,rfl,h₁,h₂⟩ := split_mul he
    have hlt : degree e' < degree (single i 1 + e') := by simp
    exact hadd (hat _ _ h₁) (ih _ hlt _ h₂)

end Tracks
end SAV.MX.Path
