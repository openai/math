module

public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.Resolution
public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.PairSpec
public import OAI.NumberTheory.Transcendence.Geo.Betti.Excision
import OAI.NumberTheory.Transcendence.Geo.Betti.MV
import OAI.NumberTheory.Transcendence.MumfordTate.Refine.RHCoh

/-! # Using cubical rh descent with Betti cohomology -/

public section
open AlgebraicGeometry
namespace OAI.NumberTheory.Transcendence
open Betti

theorem Refine.RHBound.assemblyStep [BettiExcision] [Deligne.RatioBlowup] :
    Refine.RHBound where
  bound K _ _ _ _ X hx hc s A _ n hn := by
    apply Cube.vanish_valSurj (mv_an s A) 0 _ X hx hc n (by omega)
    intro Y i hi
    have : Subsingleton (((via (SFT.anFunctor s) A).obj (Opposite.op Y)).E i) := isGE i hi
    infer_instance

theorem Cube.BettiPair.assemblyStep [BettiExcision] [Deligne.RatioBlowup] :
    Cube.BettiPair where
  qiso {_} _ s _ _ _ X _ j _ h hc _ hl hu A _ :=
    Cube.qiso_toPair (mv_an s A) X j h hc hl hu

end OAI.NumberTheory.Transcendence
