module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Construction
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.LevelThreeCurve
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Theta
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.OrbitMeasurements

/-!
# Grid builders (abstract activation)

G7–8 interface with energy and spark; still assuming RankTwo
for the full grid theorem.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Grid

open Vec LimitStates OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

structure Rates where
  speed : ℕ → ℝ
  bond : Bond
  bound : ℝ
  deriving Inhabited

section

variable [Digit] [Arena.Facts]

/-- Rate parameters sufficient for building grids. -/
def Enough (b₀ : Bond) (N : ℕ) (r : Rates) : Prop :=
  ∀ {α : Type} {B : Batch α} [B.VanishingBatch] [∀ i, (B.arena i).Spry]
    {K : LogScale B.U} {a : Activation B} {bd} {P : PairGauge} {t : Therm},
    a.TracedActivation K bd → bd .unit = b₀ → (∃ reef : SurfaceMetric.LevelThreeModel, a.Theta K reef.p) →
    Matches P → RankTwo B P K →
    0 < t.width → 0 < t.l → t.u < 1 →
    ∃ W : Square B t, a.Mark W ∧ HodgeGridData P K N r.speed W ∧
      All K N r.speed r.bond W ∧ Clear P N W r.bound

def ratesFor (b₀ : Bond) (N : ℕ) : Rates := Classical.epsilon (Enough b₀ N)
def speedFor (b₀ : Bond) (N : ℕ) : ℕ → ℝ := (ratesFor b₀ N).speed
def bondFor (b₀ : Bond) (N : ℕ) : Bond := (ratesFor b₀ N).bond
def boundFor (b₀ : Bond) (N : ℕ) : ℝ := (ratesFor b₀ N).bound

end

/-- Grid transversality, general construction, and finite resolution. -/
class Builder : Prop extends Arena.Facts where
  /-- G.8 transversality, signs and diamond lemma. -/
  tricolor [Digit] {α : Type} {B : Batch α} [B.VanishingBatch] [∀ i, (B.arena i).Spry]
    {K : LogScale B.U} (wt : B.Trace K) {P} (hP : Matches P) (t : Therm) :
    Signs P B K t
  /-- Existence of sufficient rates: G.9, G.11 and *p-adic Schanuel* low row together. -/
  enough [Digit] (b₀ : Bond) (N : ℕ) (hn : 1 ≤ N) : ∃ r, Enough b₀ N r
  /-- Any grid has finite resolution as asserted in G.11. -/
  built [Digit] {α : Type} {B : Batch α} [B.VanishingBatch] [∀ i, (B.arena i).Spry]
    {K : LogScale B.U} {a : Activation B} {bd} (ha : a.TracedActivation K bd)
    {P} (hP : Matches P) (hr : RankTwo B P K)
    {t N speeds} {W : Square B t} :
    Core P K N speeds W → a.Mark W → Built P K N speeds W

export Builder (tricolor enough built)

variable [Builder] [Digit]

lemma ratesFor_enough (b₀ : Bond) (N : ℕ) (hn : 1 ≤ N) :
    Enough b₀ N (ratesFor b₀ N) :=
  Classical.epsilon_spec (enough b₀ N hn)

variable {α : Type} {B : Batch α} [B.VanishingBatch] [∀ i, (B.arena i).Spry]
variable {K : LogScale B.U} {a : Activation B} {P : PairGauge} {t : Therm}

/-- Hodge grid existence with uniform coefficients (under RankTwo and for
activations satisfying the complementary activation and Theta specifications). -/
lemma ignite {b₀ bd} (ha : a.TracedActivation K bd) (coeff : bd .unit = b₀)
    (theta : ∃ reef : SurfaceMetric.LevelThreeModel, a.Theta K reef.p) (hP : Matches P) (hr : RankTwo B P K)
    {N} (hn : 1 ≤ N) (hw : 0 < t.width) (hl : 0 < t.l) (hu : t.u < 1) :
    ∃ W : Square B t, a.Mark W ∧ HodgeGridData P K N (speedFor b₀ N) W ∧
      All K N (speedFor b₀ N) (bondFor b₀ N) W ∧ Clear P N W (boundFor b₀ N) :=
  ratesFor_enough b₀ N hn ha coeff theta hP hr hw hl hu

end OAI.NumberTheory.Transcendence.PeriodBounds.Grid
