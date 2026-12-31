module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Campus.World
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Spell
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pins
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Valid
public import OAI.NumberTheory.Langlands.Valid
public import OAI.NumberTheory.Langlands.Base.Prime

/-!
# Main interface for stationarity, fusion, projection
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections Packet

namespace Campus

variable {t : Terrain}

/-- Campus host for all warmups from one arithmetic. -/
def Host (W : Campus t) (B : Base) (L : ℝ) : Prop :=
  ∀ (T : ETape B.P L), T.Valid → ∀ {σ : Roster} (g : Paint σ t T) {z : Zone},
    g.Warm z → ∃ (D : W.Kiosk) (d : Spell σ D.toDesk), d.Records g z

/-- Realizations of all desks in valid arithmetics. -/
def Theater (W : Campus t) (L : ℝ) : Prop :=
  ∀ D : W.Kiosk, ∃ (B : Base) (T : ETape B.P L) (s : Recital D.toDesk T),
    B.Valid ∧ T.Valid ∧ T.mult = 1 ∧ s.Laws ∧ Pins D s

end Campus

/-- Station world, proof targeted separately.
Cf. P8 continuation, generic, fusion and projection, with substantial changes. Starting from a setting for physical chambers,
a single campus suffices to move to stationary interpretations, with closure and
optimality, and to realize any of these stations in (new) arithmetic, with an
evaluation independence test. -/
class StationAPI : Prop where
  world (B : Base) [B.Valid] (t : Terrain) (L : ℝ) (h : 2 * t.L ≤ L)
    (seed : ∃ T : ETape B.P L, T.Valid) :
    ∃ W : Campus t, W.World ∧ W.Host B L ∧ W.Theater L

end OAI.NumberTheory.Langlands.GaloisReciprocity
