module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Note
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.AlignUnary

/-! # Square move

Physical input into unary alignment. One-row horizontal diagram, row
approximating the desired vector, and move at increment twice the square,
with its target depth concentrated in an arbitrarily prescribed prime.

(Proved first at Lie levels; needed on dense set at other levels.)
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve
open ED Tower Level

def Tower.Level.RowSong [Division] {B : Base} [B.R.NeutralTensor]
    {T : Tower B} (L : T.Level) (p : Nat.Primes) (v : L.height) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ D : Diagram Unit L.H.B, L.hScalar.Horizontal D ∧
    L.rowDefect D 1 v ≤ ε ∧
    L.Move (D 0) (D (twice 1)) (L.note p (2 * ‖v‖ ^ 2)) (L.note p ε) ε

class HaveLieRow [Division] : Prop where
  song {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    (q : LieQuotient T.K) (p v) : (lie q).RowSong p v

