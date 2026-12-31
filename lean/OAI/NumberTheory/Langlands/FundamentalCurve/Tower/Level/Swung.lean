module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveAria.PairingAria
public import OAI.NumberTheory.Langlands.DisplacementEnvelope
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.ProfileSlice

/-! Two returned pennants and the move between them. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith Filter Topology
open scoped CompactlySupported

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  (q : LieQuotient T.K) [(lie q).CompactLaws] {r : ℝ} {t : Tape B.P r}

/-- The move ingredient (given as an envelope). The width will later
be chosen to land in the range of radix. -/
def Swung (l : t.Label q.G) : Prop :=
  let L := lie q
  let S := L.stage false
  ∀ {s p}, L.Forte s p → ∀ {g}, l.Tip g 1 → ∀ {ε : ℝ}, 0 < ε →
  ∀ᶠ n in atTop, ∀ w : ℝ, ∃ X Y : Pennant B.P r q.G,
    X.Valid l (T.motion q) ∧ Y.Valid l (T.motion q) ∧
    X.shift = -L.divDeg p ∧ Y.shift = 0 ∧
    ∃ v : L.H.Isogeny,
      v.src = X.slotH S w (g n) ∧ v.tgt = Y.slotH S w (g n) ∧
      L.Envelope v ((p : L.CompactPt → ℝ) - ε • (L.octave s : L.CompactPt → ℝ))
        ((p : L.CompactPt → ℝ) + ε • (L.octave s : L.CompactPt → ℝ))

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
