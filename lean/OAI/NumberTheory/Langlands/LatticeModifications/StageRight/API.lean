module
public import OAI.NumberTheory.Langlands.LatticeModifications.StageRight.Act
public import OAI.NumberTheory.Langlands.Stock.Step.RoteStep
public import OAI.NumberTheory.Langlands.DG.Graph.Rep.Span

/-!
# Actor supply

The actor service works with any sufficiently good stock and wire supply in
a resolver. We also record specific competencies for step stocks.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.StageRight
open DG Windrow

variable {A : Ac.{0}} [Tensor A] [Abel A] [Measured A] {S : Store}

/-- Actors on studios over this stock. -/
structure Offers [Db.Law] (W : Stock A S) : Prop where
  spark {b} : S.Bank b → ∀ {x y}, len A x = len A y → Nonempty (Spark W b x y)
  zoom : Nonempty (W.A.Zoom (len A))
  key (z : W.A.Zoom (len A)) : Nonempty (Key z)
  thin {z : W.A.Zoom (len A)} (k : Key z) : Thin k.metal
  tails : (ink W).Tails
  go {ι : Type} {U : Studio ι} {J : Graph} {j : J.Map U.seed}
      {L : Lab ι} {m : Seal.Mode} {b}
      {r : Rig W j} :
    U.Valid L b →
    ((U.stage L).gen m).Resolves j →
    r.Good →
    Nonempty (r.Start L m) ∧
      ∀ s : r.Start L m, ∀ {z} (k : Key z), ∃ P : Player s k, P.Act

class API : Prop where
  port : Law.PortCriterion
  stepLaw : Stock.StepLaw
  offers [Db.Law] {A : Ac.{0}} [Tensor A] [Abel A] [Measured A]
      {S : Store} [DirectedStore S] (W : Stock A S) [W.Sound] :
    W.F.Scales 1 → (Db.price W.C).Complete → Offers W
  step [Db.Law] [Serre.Available.{0}] {I : Type} {u : UFrame I} [u.CI]
      {M : Ac.{0}} [Tensor M] [Abel M] [Measured M] [TensorMeasured M]
      {S : I → Store} {W : ∀ i, Stock M (S i)} [∀ i, (W i).Sound]
      {h : ∀ i, (W i).F.Scales 1} (R : Stock.Step u W h) :
    Offers R.stock

end OAI.NumberTheory.Langlands.LatticeModifications.StageRight
