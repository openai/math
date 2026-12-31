module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn.East
public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn.Fits.West
public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Sustain
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Service
import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn.Quiet

/-!
# Sustaining across the spine by two-sided price readings
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn

-- Speeds up defeq of projected categories.
set_option backward.isDefEq.lazyProjDelta false

open Supply Emission XP Keel

public theorem legacyLaw_of_flight
    [Teller.DepositLaw] [CanvasLaw] [CastLaw] [Test.RFLaw]
    [RiseLaw] [Service] [PackLaw] [PileLaw] [TieLaw] [FlightLaw] :
    LegacyLaw where
  get {_ _ _ _ _ _ _ _ _ _} {P} {_ n} h φ := by
    obtain ⟨t, k⟩ := TieLaw.tie h
    obtain ⟨_, _, ⟨tack⟩, g, ⟨coils⟩, live⟩ := FlightLaw.fly h k
    have e : P.East n :=
      ⟨h.t.life.polished.toProduction, h.large.life.polished.toProduction⟩
    refine ⟨h.lot φ, h.quiet φ, fun z => ?_⟩
    exact sustain e.ready (e.bench z) (h.stock φ) h.covers (e.feeds h k z)
      (h.row_light φ k) (.of_forall (h.quiet φ)) (h.band φ) tack coils
      (e.axle_high h k) live g (fun _ => Heart.master _ |>.toGood)

end OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn
