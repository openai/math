module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.SpreadPullback
public import OAI.NumberTheory.Transcendence.IteratedPeriods.DivisorialConnection
public import OAI.NumberTheory.Transcendence.IteratedPeriods.AlgebraicCurvature
public import OAI.NumberTheory.Transcendence.IteratedPeriods.FamilyPolarizations

/-!
# Polarization and connections on marked spreads

A split subquotient of a Tate-twisted pullback inherits polarization and
regular singularities. Its algebraic Hodge projectors satisfy Griffiths
transversality. For flat connections, regularity tested on curves implies
regularity along divisors.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.MarkedSpread

open Matrix

class SpreadConnectionTheory : Prop where
  polarization_and_regularity {W : MarkedSpread} {ι : Type} [Fintype ι] {B : RationalPrincipalOpen ι}
      {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
      {F : CohomologyFamily B} {f : B.R →+* W.A} {e : F.Frame m} {b} {a : ℤ} {S : W.System n}
      (h : S.IsSplitSubquotient ((W.pullbackSystem f F e b).tateTwist a)) :
    HasGradedPolarizations W.pointAt S.fiber ∧ HasRegularSingularities W.E W.A S.connection
  transverse {W : MarkedSpread} {ι : Type} [Fintype ι] {B : RationalPrincipalOpen ι}
      {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
      {X : CohomologyFamily B} {f : B.R →+* W.A} {e : X.Frame m} {b} {a : ℤ} {S : W.System n}
      (h : S.IsSplitSubquotient ((W.pullbackSystem f X e b).tateTwist a))
      (F : ℤ → Matrix n n W.A) (hF : ∀ p, IsIdempotentElem (F p))
      (realizes : ∀ t p, (S.fiber t).FdR id p =
        LinearMap.range ((F p).map (W.pointAt t)).mulVecLin) :
    IsGriffithsTransverse W.E W.A S.connection F

  divisorial {E A : Type} [CommRing E] [CommRing A] [Algebra E A]
    {n : Type} [Fintype n] {ω : Matrix n n Ω[A⁄E]} :
    ZeroCurvature E A ω → HasRegularSingularities E A ω → HasDivisorialRegularity E A ω

end OAI.NumberTheory.Transcendence.IteratedPeriods.MarkedSpread
