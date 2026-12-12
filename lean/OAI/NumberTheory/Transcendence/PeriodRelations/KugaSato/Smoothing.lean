module

public import Mathlib.Data.ZMod.Units

/-!
# Smoothing whole-level Siegel units
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.KugaSato

open scoped Classical

/-- Integer c suitable for smoothing the Siegel units at torsion points of order n. -/
def Smooths (c n : ℕ) := 1 < c ∧ c.Coprime (6 * n)

lemma Smooths.pos {c n : ℕ} (h : Smooths c n) : 0 < c :=
  Nat.zero_lt_one.trans h.1

lemma Smooths.coprime {c n : ℕ} (h : Smooths c n) : c.Coprime n :=
  h.2.of_dvd_right (dvd_mul_left n 6)

lemma Smooths.of_dvd {c m n : ℕ} (h : Smooths c n) (d : m ∣ n) : Smooths c m :=
  ⟨h.1, h.2.of_dvd_right (mul_dvd_mul_left _ d)⟩

lemma Smooths.mul_pow {c p n : ℕ} (h : Smooths c n) (d : p ∣ n) (k : ℕ) :
    Smooths c (n * p ^ k) := by
  refine ⟨h.1, ?_⟩
  rw [← mul_assoc]
  exact h.2.mul_right ((h.of_dvd d).coprime.pow_right k)
