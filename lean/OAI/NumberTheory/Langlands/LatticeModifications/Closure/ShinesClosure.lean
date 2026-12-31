module

public import OAI.NumberTheory.Langlands.LatticeModifications.Radiant
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir.Alights
public import OAI.NumberTheory.Langlands.LatticeModifications.WardenHop
public import OAI.NumberTheory.Langlands.LatticeModifications.FlowsInto.Influx
public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir.Wellspring
import OAI.NumberTheory.Langlands.LatticeModifications.CrownBridge
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.LinkClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.LyricTuneClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.OrdinaryClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.LanternLaw
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.HarvestClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.AirClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosurePlateau
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureLand
import OAI.NumberTheory.Langlands.AG.Concrete.ConcreteClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.SlickProof
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.GD.TileClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.BrookeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureAngle
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.MeadowQP
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.OrbitClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rate
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.RippleClosure

/-! # Ordinary posting closure -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Closure

open Filter Wall Reservoir
open scoped AG.Concrete Concrete
open AG Crewed

attribute [local instance]
  linkAPI Deck.lyricTune airAPI climateAPI deltaAPI landAPI plateauAPI ordinary haveLocale
  slick ampleAPI GD.tileAPI Ground.basisTheorem Ground.meadowQPTheorem
  Concrete.orbitLaw Shape.rateAPI_closed Sampling.rippleAPI

theorem shown {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
    {A : Ordnance S} {C : Scene S F} {t : unitBall F.K}
    (h : A.Active C t) (X : A.Rig) (d) :
    Campaign.Sticker.Shown (X.M.post X.r t C d) := by
  exact h.shown X d

theorem alights : ∀ᶠ r in wellspring.full, r.Alights := by
  exact Aquifer.alights wellspring (fun h => h) (fun S => S.lantern)

theorem shines : ∀ᶠ r in wellspring.full, ∀ c, FlowsInto r c → c.Shines := by
  filter_upwards [alights] with _ h _ f using f.shines h

end OAI.NumberTheory.Langlands.LatticeModifications.Closure
