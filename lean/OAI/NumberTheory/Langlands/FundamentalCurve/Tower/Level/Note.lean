module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Trail

/-! Price at a single place -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
open ArithmeticIntersections Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}

noncomputable def note (L : T.Level) (v : Option Nat.Primes) (m : ℝ) (x : L.CompactPt) : ℝ :=
  if x.label = v then m else 0

