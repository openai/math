module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtTrans
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Basic
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Reader

/-! # The étale operator

The complex encoding of étale transports through the reference
embedding of the p-adics.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry Matrix

namespace OAI.NumberTheory.Transcendence
open MumfordTate Groups Arith.Local

variable {k : Type} [Field k] {s t : k →+* ℂ}

namespace Cell

variable (X : Cell (SchFT k)) {i : ℤ}
  {n : Type} [DecidableEq n] [Fintype n]

abbrev etTransC (p : Nat.Primes) (σ : GQ)
    (b : X.BBasis s i n) (b' : X.BBasis t i n) : GL n ℂ :=
  GeneralLinearGroup.map (stdEmb p) (X.etTrans p σ b b')

end Cell

namespace MumfordTate

def FrameOp.et (p : Nat.Primes) (σ : GQ) : FrameOp where
  mat a := Cell.etTransC _ p σ a.b a.b

/-- Gauge determined by the étale Galois action. For use when
`s` has algebraic image fixed by `σ`. -/
def etGauge (s : k →+* ℂ) (p : Nat.Primes) (σ : GQ) : Gauge s :=
  (FrameOp.et p σ).gauge s

end MumfordTate
end OAI.NumberTheory.Transcendence
