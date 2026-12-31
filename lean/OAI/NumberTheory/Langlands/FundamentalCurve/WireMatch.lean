module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.LWire
public import OAI.NumberTheory.Langlands.Valid

/-! Absorb two equal-rank starting wires in presence of common spectator -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

class HaveMatch : Prop where
  pair {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B}
      (L : T.Level) {X Y : B.R.NG}
      (h : (L.wire X).rank = (L.wire Y).rank) :
    ∃ W : B.R.NG, 0 < (L.wire W).rank ∧
      Nonempty (IsoA ((L.wire X).tensor (L.wire W)).obj ((L.wire Y).tensor (L.wire W)).obj)

alias Tower.Level.match_wire := HaveMatch.pair

