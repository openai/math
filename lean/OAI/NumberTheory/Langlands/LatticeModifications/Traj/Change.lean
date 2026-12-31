module

public import OAI.NumberTheory.Langlands.LatticeModifications.TrajDefs

/-!
# Clock variation criterion

A small change of archimedean coordinates together with a small change of
the trajectory on the slit, controlled even through arbitrary path durations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Traj

open scoped Matrix.Norms.Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {p : Nat.Primes} (T T' : Traj p ι) (ε : ℝ)

/-- Arch error and slit cost bounded by ε. -/
structure Change : Prop where
  fin : T.Λ.fin = T'.Λ.fin
  trans : ‖(T.Λ.trans T'.Λ 1).val - 1‖ ≤ ε
  rev : ‖(T'.Λ.trans T.Λ 1).val - 1‖ ≤ ε
  strip : ∃ N : ℝ → Fr p ι, StepOn N (Digit.slit p) ∧
    (∀ D, Fr.SubTo D N T.M) ∧ (∀ D, Fr.SubTo D N T'.M) ∧
    Fr.height N ≤ Fr.height T.M + ε ∧ Fr.height N ≤ Fr.height T'.M + ε

end OAI.NumberTheory.Langlands.LatticeModifications.Traj
