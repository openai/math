module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Office
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Fest
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Loosen

/-!
# Buying a festival from a tip
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections ED HeckeLFunctions Align
open scoped InnerProductSpace PTensor
open Filter

variable [Division] [HaveHeightSpectrum]
variable {B : Base} [B.R.NeutralTensor] [B.Valid] {T : Tower B} [T.Valid]
variable {q : LieQuotient T.K} {r : ℝ} {t : Tape B.P r} {l : t.Label q.G}

attribute [local instance low] InnerProductSpace.complexToReal

variable {L M : T.Level}

variable [SecondCountableTopology T.K]

public abbrev seat (L : T.Level) : L.harmonic →ₗᵢ[ℂ] L.height :=
  LinearIsometry.id

@[expose] public def Studio.CanBook (s : L.Studio l) : Prop :=
  ∀ {u}, l.Tip u 1 → ∀ p ∈ t.uses, ∀ {g}, l.Badge g → ∀ {τ}, (lie q).Pays τ g →
    ∀ (δ ε : ℝ), 0 < δ → δ ≤ ε →
    ∀ᶠ n in atTop, ∀ {S F U}, s.Wager (u n) g S F U →
      ∀ (z : L.Z) (t : L.Loom),
        (∀ x ∈ ({1,z} : Set _), √x.scale * (δ + dist (upLoom s.le τ) t) ≤ ε) →
        L.Fest L.seat S (F.pull (projOfLE s.le)) (U.pull (projOfLE s.le))
          (L.note p g.mass) (L.note p ε) z t ε

public class Booking (L : T.Level) : Prop where
  sells {q : LieQuotient T.K} {r : ℝ} {t : Tape B.P r} {l : t.Label q.G}
    (s : L.Studio l) : s.CanBook

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
