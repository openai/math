module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.SamePrice.Return
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Spools
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Backdrop.SceneDefs
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.IsTape
public import OAI.NumberTheory.Langlands.MotionArtin
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.DualSpindle

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity

/-!
# Matching an Atlas to a dual spindle

Key arithmetic intermediary, independent of any choice of markers or of
analytic surfaces.
-/

namespace Stem

open ArithmeticIntersections FundamentalCurve

variable {B : Base}

structure Ready (T : Tower B) (A : T.Atlas) (E : Base) : Prop where
  valid : A.Valid
  unit : A.Unit
  /-- Return integrally via amplified spindle at each alphabet. -/
  spools (c : Backdrop T) {S} (b : MountOp S B.R) :
    ∃ Q : Spools (c.seat A) b E, Q.Valid

structure Linked (T : Tower B) (d : Mixed.DualSpindle B) (A : T.Atlas) :
    Prop extends Ready T A d.E where
  /-- Match prices through finite Galois projections. -/
  samePrice [d.E.R.Coherent] [B.R.Coherent]
    (c : Backdrop T) (F : GField) (proj : c.sky.G →ₜ* F.G)
    (h : ∀ x, proj (c.q.proj x) = GalCompact.artin T.K F x) :
    (c.seat A).SamePrice d.r d.s F proj

class Matchmaker : Prop where
  choose {B : Base} (T : Tower B) [T.Valid] [SecondCountableTopology T.K]
    (d : Mixed.DualSpindle B) : d.Good → ∃ A, Linked T d A

end Stem
end OAI.NumberTheory.Langlands.GaloisReciprocity
