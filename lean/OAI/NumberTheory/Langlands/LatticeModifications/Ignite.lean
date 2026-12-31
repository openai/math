module

public import OAI.NumberTheory.Langlands.LatticeModifications.Candle
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill.Cartwheel
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneWitness

/-! # Spark for the raw crew -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications
open Chord PIT

-- Control projection reductions
set_option backward.isDefEq.lazyProjDelta false

variable [Test.PushLaw] [CoinLaw] [DG.RoofLaw] [CastLaw]

namespace PIT.Playbill

theorem Stocked.guided
    {J D ι : Type} [AddCommGroup D] {M : Machine J} {B : Playbill M D ι}
    {Y : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Mint B.studio.heart} {r : ℝ} {n : ℕ}
    (v : B.Stocked n) (y : Y.Good r)
    (l : B.test.Launchpad) (h : B.edict.Bends) (g : B.edict.Gust) :
    B.Guided l h g Y := by
  intro u e
  have d := v.correct.shadow y
  refine Tilt.Steer.coaches (Test.clean v.rich.resolves) v.correct.positive d ?_
  exact ((Cartwheel.revolves B g h u v.cast e).post Y.up).steer
    d.some (Test.Launchpad.winds (g.pulse h) l Y.metal _)

end PIT.Playbill

namespace Wall.Counter

variable [Test.SlabLaw] [ReliefAPI]

theorem ignite (launch : ∀ {ι : Type} (S : Test ι), Nonempty S.Launchpad)
    {J D σ : Type} [AddCommGroup D] [Finite σ]
    {R : Roster} {S : Wall.Shape R} {Q : Counter S σ} {M : Machine J}
    {B : Playbill M D Q.ι} {b : Q.E →+ D}
    (k : Q.Bond B.edict b)
    {n} (v : B.Stocked n) {Y : Mint B.studio.heart} {r}
    (y : Y.Good r) (a : B.test.Feasible Y.metal.C) (d : Q.E) :
    B.Spark Y a (turnbill b k.accord.eff d) (Q.desk.v d)
      ((Q.relief B.edict b d).mark Y.metal.C) :=
  k.spark v y (launch _).some (ReliefAPI.bends k.basic)
    (v.guided y _ _) a d

end Wall.Counter
end OAI.NumberTheory.Langlands.LatticeModifications
