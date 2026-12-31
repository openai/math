module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Libretto
public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalParadeLiftAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalParadeAPI

/-!
# Widened parade
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable {L : T.Level}
open ED
variable [SecondCountableTopology T.K] [Division]
variable {d : Type} [Fintype d]
variable {q : LieQuotient T.K} {r : ℝ} {t : Tape B.P r} {l : t.Label q.G}

@[expose] public section

structure Casing (L : T.Level) (l : t.Label q.G) (d : Type) [Fintype d] where
  F : Parade B.P r q.G d
  map : BasedMap ((lie q).horiz false).F (L.horiz false).F

namespace Casing

variable (c : L.Casing l d)

structure OK : Prop where
  le : lie q ≤ L
  map : (lie q).D.sub.IsInclusion L.D.sub c.map
  setup : l.RunSetup (T.motion q)
  valid : c.F.Valid l (T.motion q) B.heightScalar
  facts : c.F.Facts l B.heightScalar
  pennant (W) : (c.F W).Facts l
  lift : c.F.LiftKit (T.motion q) false l B.heightScalar

abbrev stand (q : LieQuotient T.K) := (lie q).D.sub.stage false
abbrev input (w f) := c.F.slotH (stand q) w f
abbrev slot (w f) := (c.input w f).post c.map.bundleAF
abbrev wire (w) := c.F.Twires w
abbrev tape (w) := (c.wire w).post (L.horiz false).F.toAF
abbrev eff (w : ℝ) (W) := w + c.F.shift W
abbrev bud (w) (f : Profile q.G) (W) : (lie q).Funnel (c.wire w W) :=
  ⟨c.input w f W,c.F.evalH (stand q) w f W⟩
abbrev horn (w f W) := (c.bud w f W).send c.map.toBasedTMap

abbrev libretto (w : ℝ) (f g : Profile q.G) : L.Libretto d :=
  ⟨c.wire w,c.slot w g,c.slot w f,fun W => (c.horn w g W).arrow,
    fun W => (c.horn w f W).arrow⟩

end Casing
end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
