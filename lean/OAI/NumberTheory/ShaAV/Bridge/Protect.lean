module

public import OAI.NumberTheory.ShaAV.SF.Base
public import OAI.NumberTheory.ShaFiniteness.Spec.Theta
import OAI.NumberTheory.ShaFiniteness.Spec.Closure
import OAI.NumberTheory.ShaFiniteness.Pad.Global

/-!
# One field for all switches

Adapted from `ShaFiniteness.Spec.Stage`. Use the normal-closure and
trinomial lemmas of `ShaFiniteness.Spec`. There is no need for
a starter here since every request field will contain the base.
-/

@[expose] public section
noncomputable section

namespace SAV.Bridge

open OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits Real Filter
open Spec (Calm Opens batch batch_le batch_unram batch_bound)

/-- Status of one request field before combining fields. -/
structure Source (S : Finset Nat.Primes) (u : ParamV) (p : Nat.Primes)
    (L : Amb) [NumberField L] : Prop where
  unram : Unram L p
  logdeg : log (Module.finrank ℚ L) ≤ u.P ^ 110
  disc : rdLog L ≤ u.P ^ 900
  exc : ∀ q ∈ S, ∀ e : Pad q, localDiff L e ≤ u.L * √u.L

/-- Status of one request field inside the final common field. At each
prime where the request can possibly be involved, θ yields a uniformizer
and the different is controlled. -/
structure Ready (u : ParamV) (K : Amb) [NumberField K] (θ : ℂ)
    (L : Amb) [NumberField L] : Prop where
  le : L ≤ K
  disc : rdLog L ≤ u.P ^ 900
  protect : ∀ q, ¬Unram L q →
    Opens K q θ ∧ diffLog K q ≤ 2 * (log q.val + u.P ^ 110)

def Room (S : Finset Nat.Primes) (u : ParamV) : Prop :=
  (∑ _ ∈ S, 2 * (u.L * √u.L)) ≤ u.L ^ 2

lemma room (S : Finset Nat.Primes) (g : ℕ) : ∀ᶠ u in largeV g, Room S u := by
  filter_upwards [
    ParamV.tendsto_L.eventually (eventually_ge_atTop ((S.card : ℝ) ^ 4))
  ] with u hu
  rw [Room, Finset.sum_const, nsmul_eq_mul]
  money only [hu]

attribute [local instance] pads

variable {S : Finset Nat.Primes} {u : ParamV} {p : Nat.Primes}

/-- Combine all request fields and adjoin the unit parameter θ.
Conclusions hold even after passing to a larger field with no new
ramification at specified primes T. -/
lemma launch (hr : Room S u)
    {ι : Type} [Finite ι] [Nonempty ι] (L : ι → Amb) [∀ i, NumberField (L i)]
    (h : ∀ i, Source S u p (L i)) :
    ∃ (K₁ : Amb) (_ : NumberField K₁) (_ : IsGalois ℚ K₁)
      (T : Finset Nat.Primes) (θ : ℂ),
      (∀ i, L i ≤ K₁) ∧ p ∈ T ∧ θ ∈ K₁ ∧
      (∀ q (e : Pad q), ‖e θ‖ = 1) ∧ (∀ g : AutC, ‖g θ‖ ≤ exp 1) ∧
      ∀ (K : Amb) [NumberField K], (∀ q ∈ T, Calm K₁ K q) →
        Unram K p ∧ (∑ q ∈ S, diffLog K q) ≤ u.L ^ 2 ∧ ∀ i, Ready u K θ (L i) := by
  classical
  let i₀ : ι := Classical.ofNonempty
  let M := batch (L i₀) L
  have le (i) : L i ≤ M := batch_le ..
  obtain ⟨U, hU⟩ := out_finset (cofinite_unram M)
  let T := insert p (S ∪ U)
  have hp : p ∈ T := Finset.mem_insert_self ..
  obtain ⟨K₁, _, _, θ, h₁, hθ, hu, ha, ht⟩ := Spec.theta M T
  refine ⟨K₁, inferInstance, inferInstance, T, θ, fun i => (le i).trans h₁,
    hp, hθ, hu, ha, ?_⟩
  intro K _ hc
  have cost {q : Nat.Primes} (hq : q ∈ T) {r : ℝ}
      (hr : ∀ i, ∀ e : Pad q, localDiff (L i) e ≤ r) : diffLog K q ≤ 2 * r :=
    (hc q hq).cost.trans ((ht q hq).1.cost.trans (batch_bound _ _ (hr i₀) hr))
  refine ⟨?_, ?_, fun i => ⟨(le i).trans (h₁.trans (hc p hp).le), (h i).disc, ?_⟩⟩
  · exact (hc p hp).unram <| (ht p hp).1.unram <|
      batch_unram _ _ (h i₀).unram (fun i => (h i).unram)
  · exact le_trans (Finset.sum_le_sum fun q hq =>
      cost (by simp [T, hq]) (fun i => (h i).exc q hq)) hr
  · intro q hn
    have hqU : q ∈ U := by
      by_contra hq
      exact hn (Pads.unram_mono (le i) (hU q hq))
    have hq : q ∈ T := by simp [T, hqU]
    exact ⟨(hc q hq).opens (ht q hq).2, cost hq (fun j e =>
      (Pads.localDiff_bound ..).trans (add_le_add le_rfl (h j).logdeg))⟩

end SAV.Bridge
