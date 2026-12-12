module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Calculus

/-! Quotient readings and target distances in K3prep. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit Arena

variable [Digit]

structure Probe (X : Type) [AddCommGroup X] where
  Q : Type
  K : Type
  [qalpha : Alphabet Q]
  [kalpha : Alphabet K]
  [qgrp : AddCommGroup Q]
  [kgrp : AddCommGroup K]
  e : X ≃ Q × K
  good : GoodChart e

namespace Probe

attribute [instance] qalpha kalpha qgrp kgrp

variable {X : Type} [AddCommGroup X]

def reading (q : Probe X) (A : Arena) (t : ℝ) : A X :=
  run q.e.symm (A.anchor q.Q t ⊠ A.anchor q.K 0)

/-- d_sought at a given center x. -/
def sought (q : Probe X) (k t : ℝ) {A : Arena} (x : A X) : ℝ :=
  dist x (q.reading A t) / √(Real.log k)

end Probe
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
