module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.ThermalScales
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.PacketSequences
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.GridBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.OriginalSpaces
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.TemplateLaws
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.TemperatureCondition

/-!
Choices of thermal data and grid, including the one used for K.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.DiagramBounds

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Arena LimitStates

section ExactCosts
variable {ι : Type} {u : Ultrafilter ι} [Digit] [OriginalSpaceLaws]

/-- Admissible thermal data. Side convention for specialization is east.
Policy chooses the auxiliary registers as in MetricCompletion. -/
structure ExactCosts (k : LogScale u) where
  candle (i : ι) : GateScale (k.height i)
  policy (i : ι) : (candle i).fuel.Policy
  matchedTemperature (i : ι) : (candle i).fuel.MatchedTemperature
  flagTemplateLaws (i : ι) : Fact (FlagTests.FlagTemplateLaws (candle i).fuel.C)

attribute [local instance] ExactCosts.policy ExactCosts.matchedTemperature ExactCosts.flagTemplateLaws

variable {k : LogScale u}

@[implicit_reducible] def ExactCosts.B (h : ExactCosts k) : Batch ι :=
  asBatch k fun i => (h.candle i).fuel.A

def ExactCosts.East (h : ExactCosts k) : Prop :=
  ∀ i b, (h.candle i).pod.s b = .east

end ExactCosts

variable [Digit] [OriginalSpaceLaws] [Arena.Facts]
    {V : Chapel} {I ι : Type} {u : Ultrafilter ι}
    (k : LogScale u) (a : ι → Hour V I) (t : Therm)

/-- For one packet sequence. Pick includes extending the complex embedding. -/
structure PacketGrid where
  hearth : ExactCosts k
  grid : Square hearth.B t
  packet : ι → I
  pick (i : ι) : (a i).Choice (packet i)

variable {k a t} (e : PacketGrid k a t)

namespace PacketGrid

def Clear (N : ℕ) : Prop := GridBounds k N e.grid

variable (E : ArchCharts V)

/-- Any common grid range, not necessarily the one chosen initially.
Positive-cap interval fixed. -/
def Admissible : Prop :=
  e.hearth.East ∧ ∃ N, 1 ≤ N ∧ e.Clear N ∧ ∀ j, (E j).Plays N

def vista : EvaluationWindow a where
  packet := e.packet
  pick := e.pick
  arch := e.hearth.B.arena
  motifs i j := (E j).deposit e.grid i

end PacketGrid

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.DiagramBounds
