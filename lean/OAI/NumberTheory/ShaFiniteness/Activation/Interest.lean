module

public import OAI.NumberTheory.ShaFiniteness.Jets.MatrixKit
public import OAI.NumberTheory.ShaFiniteness.Gauge.Tilt
public import OAI.NumberTheory.ShaFiniteness.Slots
public import OAI.NumberTheory.ShaFiniteness.FS.BranchAPI
public import OAI.NumberTheory.RankCircuits.Place.API

/-!
# Summing ramification errors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.RankCircuits EC Param Filter
open scoped BigOperators

namespace Script

variable (D : Script)

abbrev patch (I : Finset Nat.Primes) : Finset (FinPlace D.K) :=
  I.sigma (fun _ => Finset.univ)

lemma patch_sum (I : Finset Nat.Primes) (f : FinPlace D.K → ℝ) :
    ∑ v ∈ D.patch I, D.wt v * f v = ∑ q ∈ I, 𝔼 v : FinEmb D.K q, f ⟨q,v⟩ := by
  unfold patch wt
  rw [Finset.sum_sigma]
  simp only [← Finset.mul_sum, Finset.expect_eq_sum_div_card, Finset.card_univ,
    D.card_finEmb, div_eq_inv_mul]

lemma patch_adequate {p : FinPlace D.K → Prop} (h : ∀ᶠ v in cofinite, p v) :
    ∃ I : Finset Nat.Primes, ∀ v ∉ D.patch I, p v := by
  classical
  refine ⟨(mem_cofinite.mp h).toFinset.image Sigma.fst, ?_⟩
  intro v
  contrapose!
  intro hv
  exact Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem _ (by simpa), Finset.mem_univ _⟩

end Script

namespace Activation
open Classical

variable {E : Geo} {u : Param} {D : ActData E u}
variable {M : Type} (q : ℚ) (S : Switch D.arena M)


@[money_unfold] def fringe (u : Param) (q : ℚ) := scale q / u.P ^ (2*A)

def interest (v : FinPlace D.K) :=
  6 * diffLog D.K v.1 *
    (if v.1 ∈ D.arena.exc then 5*C0 * scale q
     else if D.arena.Hot v.1 ∧ S.Involved v.2 then fringe u q else 0)

lemma interest_exc {v} (h : v.1 ∈ D.arena.exc) :
    interest q S v = 6 * diffLog D.K v.1 * (5*C0 * scale q) := by
  rw [interest, ite_eq_left h]

lemma interest_unram {v} (h : Unram D.K v.1) :
    interest q S v = 0 := by
  rw [interest, h.diffLog_eq, mul_zero, zero_mul]

lemma interest_hot {v} (h : D.arena.Hot v.1) :
    interest q S v = 6 * diffLog D.K v.1 * (if S.Involved v.2 then fringe u q else 0) := by
  simp [interest, h.1, h]

def interestA (D : ActData E u) (r) := if r ∈ D.arena.exc then diffLog D.K r else 0

def interestB (r) := if D.arena.Hot r then
    diffLog D.K r * 𝔼 v : FinEmb D.K r, (if S.Involved v then (1 : ℝ) else 0)
  else 0

lemma expect_interest (r) :
    (𝔼 v : FinEmb D.K r, interest q S ⟨r,v⟩) =
      6 * interestA D r * (5*C0 * scale q) + 6 * interestB S r * fringe u q := by
  by_cases h : D.arena.Hot r
  · simp only [interest, interestA, interestB, ite_eq_right h.1, h, true_and, ite_true,
      mul_zero, zero_mul, zero_add]
    rw [← mul_assoc, Finset.mul_expect, Finset.expect_mul]
    exact Finset.expect_congr rfl fun _ _ => by split <;> ring
  · simp [interest, interestA, interestB, h]

lemma interest_sum (I : Finset Nat.Primes) :
    ∑ v ∈ D.script.patch I, D.script.wt v * interest q S v ≤ scale q * u.L ^ 3 := by
  have ha : ∑ r ∈ I, interestA D r ≤ u.L ^ 2 := by
    unfold interestA
    rw [← Finset.sum_filter]
    exact (Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ h => (Finset.mem_filter.mp h).2)
      (fun _ _ _ => diffLog_nonneg ..)).trans D.arena.exc_cost
  have hb : ∑ r ∈ I, interestB S r ≤ u.P ^ A := by
    unfold interestB
    rw [← Finset.sum_filter]
    refine le_of_eq_of_le ?_ (S.light (I.filter D.arena.Hot) (fun _ h => (Finset.mem_filter.mp h).2))
    refine Finset.sum_congr rfl fun r _ => ?_
    refine congrArg ((diffLog D.K r) * ·) (Finset.expect_congr rfl fun v _ => ?_)
    by_cases h : S.Involved v
    · exact (ite_eq_left h).trans (ite_eq_left (show ∃ i σ τ, _ from h)).symm
    · exact (ite_eq_right h).trans (ite_eq_right (show ¬∃ i σ τ, _ from h)).symm
  rw [D.script.patch_sum]
  simp_rw [expect_interest, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  refine le_trans (b := 6 * u.L ^ 2 * (5*C0 * scale q) + 6 * u.P ^ A * fringe u q) ?_ ?_
  · gcongr <;> money
  · money

end Activation
end OAI.NumberTheory.ShaFiniteness
