module

public import Mathlib.RingTheory.DividedPowers.DPMorphism
public import Mathlib.RingTheory.Localization.Ideal

/-!
# Localization of divided powers

`OAI.NumberTheory.Transcendence.exists_localized_pd`: along a localization there are
compatible divided powers on the extended ideal. We check independence
of denominators and the axioms directly by clearing denominators.
-/

public section

namespace OAI.NumberTheory.Transcendence

variable {A B : Type*} [CommSemiring A] [CommSemiring B] [Algebra A B]
  (M : Submonoid A) [IsLocalization M B] {I : Ideal A} (p : DividedPowers I)

local notation "f" => algebraMap A B
local notation "K" => I.map (algebraMap A B)

open IsLocalization
namespace LocalizePD

private lemma clear_iff (y : B) :
    y ∈ K ↔ ∃ x ∈ I, ∃ s : M, f s * y = f x := by
  rw [mem_map_algebraMap_iff M]
  exact ⟨fun ⟨⟨⟨x, hx⟩, s⟩, e⟩ => ⟨x, hx, s, (mul_comm ..).trans e⟩,
    fun ⟨x, hx, s, e⟩ => ⟨(⟨x, hx⟩, s), (mul_comm ..).trans e⟩⟩

private lemma clear₂ {y z : B} (hy : y ∈ K) (hz : z ∈ K) :
    ∃ s : M, (∃ x ∈ I, f s * y = f x) ∧ (∃ x ∈ I, f s * z = f x) := by
  obtain ⟨x, hx, s, e⟩ := (clear_iff M y).mp hy
  obtain ⟨w, hw, t, d⟩ := (clear_iff M z).mp hz
  exact ⟨s * t, ⟨_, I.mul_mem_left t hx, by rw [mul_comm, Submonoid.coe_mul,
    map_mul, map_mul, ← mul_assoc, mul_comm y, e, mul_comm]⟩,
    ⟨_, I.mul_mem_left s hw, by rw [Submonoid.coe_mul, map_mul, mul_assoc, d, map_mul]⟩⟩

private lemma value (n : ℕ) (y : B) :
    ∃ z : B, (y ∉ K → z = 0) ∧
      ∀ (s : M) (x), x ∈ I → f s * y = f x →
        (f s) ^ n * z = f (p n x) := by
  by_cases hy : y ∈ K
  · obtain ⟨x, hx, s, e⟩ := (clear_iff M y).mp hy
    obtain ⟨z, ez⟩ : ∃ z, (f s) ^ n * z = f (p n x) :=
      ((map_units B s).pow n).smul_bijective.surjective _
    refine ⟨z, by simp [hy], ?_⟩
    intro t w hw d
    have k : f (t * x) = f (s * w) := by rw [map_mul, map_mul, ← e, ← d, mul_left_comm]
    obtain ⟨u, eu⟩ := exists_of_eq (M := M) k
    apply ((map_units B s).pow n).mul_left_cancel
    rw [mul_left_comm, ez]
    apply ((map_units B u).pow n).mul_left_cancel
    simpa only [p.dpow_mul (I.mul_mem_left _ hx), p.dpow_mul (I.mul_mem_left _ hw),
      p.dpow_mul hx, p.dpow_mul hw, map_mul, map_pow] using congrArg (fun a => f (p n a)) eu
  · exact ⟨0, fun _ => rfl, fun s x hx e => (hy ((clear_iff M y).mpr ⟨x, hx, s, e⟩)).elim⟩

end LocalizePD

open LocalizePD

include M in
/-- Localize divided powers. -/
lemma exists_localized_pd {J : Ideal B} (he : J = K) :
    ∃ q : DividedPowers J, p.IsDPMorphism q f := by
  subst he
  choose g null val using value (B := B) M p
  refine ⟨{
    dpow := g
    dpow_null := null _ _
    dpow_zero {y} hy := by
      obtain ⟨x, hx, s, e⟩ := (clear_iff M y).mp hy
      simpa [p.dpow_zero hx] using val 0 y s x hx e
    dpow_one {y} hy := by
      obtain ⟨x, hx, s, e⟩ := (clear_iff M y).mp hy
      apply (map_units B s).mul_left_cancel
      rw [e]
      simpa [p.dpow_one hx] using val 1 y s x hx e
    dpow_mem {n y} hn hy := by
      obtain ⟨x, hx, s, e⟩ := (clear_iff M y).mp hy
      exact (clear_iff M _).mpr ⟨_, p.dpow_mem hn hx, s ^ n,
        by simpa using val n y s x hx e⟩
    dpow_add := ?_
    dpow_mul := ?_
    mul_dpow := ?_
    dpow_comp := ?_
  }, { ideal_comp := le_rfl, dpow_comp := ?_ }⟩
  · intro n y z hy hz
    obtain ⟨s, ⟨x, hx, e⟩, w, hw, d⟩ := clear₂ M hy hz
    apply ((map_units B s).pow n).mul_left_cancel
    rw [val _ _ s _ (add_mem hx hw) (by rw [mul_add, e, d, map_add]),
      p.dpow_add hx hw, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [map_mul, ← val _ _ _ _ hx e, ← val _ _ _ _ hw d, mul_mul_mul_comm,
      ← pow_add, Finset.mem_antidiagonal.mp hk]
  · intro n b y hy
    obtain ⟨x, hx, s, e⟩ := (clear_iff M y).mp hy
    obtain ⟨⟨a, t⟩, ha⟩ := surj M b
    have d : f t * b = f a := (mul_comm ..).trans ha
    apply ((map_units B (t * s)).pow n).mul_left_cancel
    rw [val _ _ _ _ (I.mul_mem_left a hx) (by rw [Submonoid.coe_mul, map_mul,
          mul_mul_mul_comm, d, e, map_mul]),
        p.dpow_mul hx, map_mul, map_pow, ← d, ← val _ _ _ _ hx e, mul_pow, mul_mul_mul_comm,
        Submonoid.coe_mul, map_mul, mul_pow]
  · intro m n y hy
    obtain ⟨x, hx, s, e⟩ := (clear_iff M y).mp hy
    apply ((map_units B s).pow (m + n)).mul_left_cancel
    rw [mul_left_comm _ (Nat.cast _), val _ _ _ _ hx e, pow_add, mul_mul_mul_comm,
      val _ _ _ _ hx e, val _ _ _ _ hx e, ← map_mul, p.mul_dpow hx, map_mul, map_natCast]
  · intro m n y hn hy
    obtain ⟨x, hx, s, e⟩ := (clear_iff M y).mp hy
    apply ((map_units B s).pow (m * n)).mul_left_cancel
    rw [mul_left_comm _ (Nat.cast _), val _ _ _ _ hx e, pow_mul', ← map_pow,
      ← show ((s ^ n : M) : A) = (s : A) ^ n from rfl,
      val _ _ _ _ (p.dpow_mem hn hx) (by simpa using val n _ _ _ hx e),
      p.dpow_comp hn hx, map_mul, map_natCast]
  · intro n x hx
    simpa using val n (f x) 1 x hx (by simp)

end OAI.NumberTheory.Transcendence
