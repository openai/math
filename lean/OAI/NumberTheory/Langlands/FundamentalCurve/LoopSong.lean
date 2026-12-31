module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Trail
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.ProfileSlice

/-! Pitch tune move: a loop calibrating one profile modulo one prime. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith Filter Topology
open scoped CompactlySupported

def LoopSong {B : Base} [B.R.NeutralTensor] {T : Tower B}
    (L : T.Level) [L.CompactLaws] (v : Pitch) (s : Finset Pitch)
    (p : C_c(L.CompactPt, ℝ)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : L.H.Bundle, L.Move A A (L.tune v p)
    (ε • (L.octave s : L.CompactPt → ℝ)) ε

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

namespace OAI.NumberTheory.Langlands.FundamentalCurve
open Tower Level

class HaveLieLoop : Prop where
  song {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K]
    (q : LieQuotient T.K) [(lie q).CompactLaws]
    {s p} {v : Nat.Primes} (hv : some v ∈ s) (hp : (lie q).Forte s p) :
    (lie q).LoopSong v s p

end OAI.NumberTheory.Langlands.FundamentalCurve
