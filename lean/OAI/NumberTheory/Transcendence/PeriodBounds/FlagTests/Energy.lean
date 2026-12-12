module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.ApartmentTracks

/-!
# Polynomial appearing in the metric
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests

variable {n : ℕ}

def energy (c : ℝ) (p : Pos n) : ℝ :=
  (c/2) * ∑ i, (p.1 i ^ 2 + p.2 i ^ 2)

@[simp] lemma energy_zero (c : ℝ) : energy c (0 : Pos n) = 0 := by simp [energy]

lemma energy_nonneg {c : ℝ} (hc : 0 ≤ c) (p : Pos n) : 0 ≤ energy c p := by
  unfold energy
  positivity

lemma energy_smul (c t : ℝ) (p : Pos n) :
    energy c (t • p) = t^2 * energy c p := by
  simp only [energy, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_pow,
    ← mul_add, ← Finset.mul_sum]
  ring

lemma energy_cons (c : ℝ) (p : Pos (n+1)) :
    energy c p = (c/2) * (p.1 0 ^ 2 + p.2 0 ^ 2) + energy c p.tail := by
  rw [energy, Fin.sum_univ_succ, mul_add]
  rfl

lemma Plan.energy_pos {X Y : Type} {g : AddCommGroup X} {k : AddCommGroup Y}
    (e : Plan g k n) (c : ℝ) (p : Pos n) :
    energy c (e.pos p) = energy c p := by
  simp only [energy, Finset.sum_add_distrib, pos]
  rw [Equiv.sum_comp e.b (fun i => p.1 i ^ 2), Equiv.sum_comp e.t (fun i => p.2 i ^ 2)]

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
