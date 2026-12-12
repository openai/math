module

public import OAI.NumberTheory.Transcendence.MumfordTate.Example.Concrete
import OAI.NumberTheory.Transcendence.MumfordTate.Example.Evaluation
import OAI.NumberTheory.Transcendence.Shared.PrimeLogs

/-!
# Concrete checks for ex:logs
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Example

lemma geometry23 : Geometry23 where
  immersion := by
    refine closed_includeMarks fun i j h => ?_
    have e := congrArg Units.val h
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [marks23] at e
  loop t := choice23.coord_path none t
  paths i t := by
    rw [Choice.coord_path, Complex.ofReal_exp, Complex.ofReal_mul]
    rfl

lemma logs23_linear : LinearIndependent ℚ (row logs23) := by
  let f : Fin 2 → Nat.Primes := ![⟨2,Nat.prime_two⟩, ⟨3,Nat.prime_three⟩]
  have hf : Function.Injective f := by decide +revert
  convert linearIndependent_tatePeriod_primeLog.comp (Option.map f) (Option.map_injective hf)
    using 1
  funext i
  cases i with
  | none => rfl
  | some i => fin_cases i <;> rfl

end OAI.NumberTheory.Transcendence.MumfordTate.Example
