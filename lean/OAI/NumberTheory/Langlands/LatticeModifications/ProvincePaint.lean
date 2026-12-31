module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dab
public import OAI.NumberTheory.Langlands.LatticeModifications.Terrain.Climate
import OAI.NumberTheory.Langlands.LatticeModifications.Frac
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic

/-!
# Wages on the land
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications

lemma Schedule.dab_chip_top {Leg : Type} {c : ClockData Leg} (s : Schedule c) (A) :
    s.dab Badge.chip ⊤ A = s.pigment A := by
  apply Finset.sum_congr rfl
  intro b _
  change ((b.q : ℝ) * WorkerSet.width ⊤) • _ = _
  rw [WorkerSet.width_top, mul_one]

namespace Terrain

variable {F : Type} [Field F] [NumberField F] {p : Nat.Primes}
  {S : FieldSetup F} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  (t : Terrain l y)

lemma sigma (A) : t.sched.sigma A = 1 := by
  simp [Schedule.sigma, Schedule.weight, Schedule.vol]

lemma wage (A) :
    t.sched.wage Badge.chip ⊤ A = t.sched.harvest A := by
  simp only [Schedule.wage, sigma, one_mul, Schedule.dab_chip_top, Schedule.harvest,
    Schedule.yield_pigment]
  rfl

end Terrain
end OAI.NumberTheory.Langlands.LatticeModifications
