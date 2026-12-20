module
public import OAI.NumberTheory.RankCircuits.Place.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

/-- The absolute value on `Cp p`. Sharing this term between tariffs lets
the kernel compare them without unfolding the norm on the completion. -/
def cpAbsoluteValue (p : Nat.Primes) : AbsoluteValue (Cp p) ℝ :=
  NormedField.toAbsoluteValue _

theorem cpAbsoluteValue_nat_le_one (p : Nat.Primes) (n : ℕ) :
    cpAbsoluteValue p (n : Cp p) ≤ 1 := by
  have norm_eq {F : Type} [NormedField F] (x : F) :
      NormedField.toAbsoluteValue F x = ‖x‖ := rfl
  rw [cpAbsoluteValue, norm_eq, cp_norm_nat]
  simpa using Padic.norm_int_le_one (p := p.val) n

end OAI.NumberTheory.RankCircuits
