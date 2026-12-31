module

public import OAI.NumberTheory.Langlands.LatticeModifications.Period.Defs

/-!
# Gauge transformations between periods
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Period

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def castQ (K : Type*) [Field K] [CharZero K] : GL ι ℚ →* GL ι K :=
  GeneralLinearGroup.map (algebraMap ℚ K)

lemma val_castQ (K : Type*) [Field K] [CharZero K] (g : GL ι ℚ) :
    (castQ K g).val = g.val.map (algebraMap ℚ K) := rfl

variable (Λ Λ' : Period ι)

/-- Corresponding real transition matrix. -/
def trans (g : GL ι ℚ) : GL ι ℝ := Λ'.real * castQ ℝ g * Λ.real⁻¹

/-- Preserves lattices away from p (in both directions). -/
def Away (p : ℕ) (g : GL ι ℚ) : Prop :=
  ∀ q [Fact q.Prime], q ≠ p →
    lat (castQ ℚ_[q] g * Λ.fin q) = lat (Λ'.fin q)

/-- Gauge preserves periods away from p, in physical coordinates. -/
def Gauge (p : ℕ) (g : GL ι ℚ) : Prop :=
  Λ.Away Λ' p g ∧ Λ.trans Λ' g = 1

lemma trans_one : Λ.trans Λ 1 = 1 := by simp [trans]

lemma trans_mul (Λ'' : Period ι) (g' g : GL ι ℚ) :
    Λ.trans Λ'' (g' * g) = Λ'.trans Λ'' g' * Λ.trans Λ' g := by simp [trans, mul_assoc]

lemma trans_inv (g : GL ι ℚ) :
    Λ'.trans Λ g⁻¹ = (Λ.trans Λ' g)⁻¹ := by simp [trans, mul_assoc]

end OAI.NumberTheory.Langlands.LatticeModifications.Period
