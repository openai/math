module

public import OAI.NumberTheory.Transcendence.Shared.JetMat

/-! # Cauchy step, raw matrix

*Arithmetic estimates*, H.4(a), K.3.1.

The interface separates the construction from its applications.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift

open PowerSeries
open scoped Kronecker

/-- Raw Cauchy step. A at input, B at output (rectangular allowed).
Multiply the jet by A, retaining d terms; translate the resulting
polynomial to the output center and multiply by B, retaining m terms;
translate the resulting polynomial back, reading d terms. -/
def gate {R : Type*} {U : Type*} {V : Type*} [CommRing R] [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] (d m : ℕ) (δ : R)
    (A : Matrix V U R⟦X⟧) (B : Matrix U V R⟦X⟧) :
    Matrix (U × Fin d) (U × Fin d) R :=
  ((1 : Matrix U U R) ⊗ₖ translateMat d m (-δ)) *
    (jetMat m B * (((1 : Matrix V V R) ⊗ₖ translateMat m d δ) * jetMat d A))

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift
