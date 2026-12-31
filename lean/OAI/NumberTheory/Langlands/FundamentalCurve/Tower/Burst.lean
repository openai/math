module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Program
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Burst.Doppler
import OAI.NumberTheory.Langlands.FundamentalCurve.Concert
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Relay
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Single
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Loud
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.StandardClosureIndex
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Choral
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveExtraScores.Extra
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveUnaryGates.Gates
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.FormsClosureLanguage

/-!
# The continuity test on a field stage alone
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open Standard Canvas Burst Forms ED

open scoped ED.Standard Forms.Actual CanvasCast

variable {B : Base} [B.R.NeutralTensor] [B.Valid] (T : Tower B)
  [SecondCountableTopology T.K] [T.Valid]
  [∀ L : T.Level, L.CompactLaws] [∀ L : T.Level, L.CoreScores]
  [T.ApertureRules] [T.Sized] [T.Fabric] [T.high.Table]
  [HaveStabilizers]

variable {b : T.canvas.Baton}

/-- We can also audition with burst decoration. -/
theorem encore
    (h : letI := B.scalarAlgebra; T.Intonation b) :
    ∃ U, Ovation T.canvas.span U ∧ T.Recital U b.phases.card := by
  have := HaveExtraScores.proved
  have := HaveUnaryGates.proved
  have := haveComponent B.k
  obtain ⟨_,p,-⟩ := T.enrolled h
  obtain ⟨_,o,w⟩ := T.concert p.book p.registry p.deletion
    (T.properKey T.indexStage)
  exact ⟨_,o,T.recital b h w⟩

open Radio Sites

/-- Intrinsic continuity reading with no projection assumed.
-/
theorem doppler_iff
    (h : letI := B.scalarAlgebra; T.Intonation b)
    {k : Type} [Field k] [Algebra K0 k]
    {D : Radio.Clock k} {e : Retag k B.k}
    {I : Cof} {F : OpenSubgroup T.canvas.K}
    {a : T.canvas.Here F (stageId I)}
    {r : Link e D (venue b.phases.card a)} (g : r.Dense)
    {i j : Type} [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]
    {V : TimedVerse a i} {W : FrameLaw D.floor j}
    (m : Burst.Matched b.phases.card a r V W) :
    doppler D W ↔ Continuous (fun t : Shape.Time => beat V (Disc.of t)) := by
  obtain ⟨_,o,c⟩ := T.encore h
  obtain ⟨α,⟨q⟩,k',-,⟨t⟩⟩ := (T.relay c e).2
  have := haveComponent k
  have := haveComponent B.k
  have := haveOmega k
  exact intrinsic T.signalLights t g o q T.loud.resounds m

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
