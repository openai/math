module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.Spots
import OAI.NumberTheory.Transcendence.Groups.RSys.Tate
import OAI.NumberTheory.Transcendence.Groups.RSys.Subquotient

/-!
# Assembly of measurements with spot checks

Reduction to universal systems and Betti premeasurement.
-/

public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

open Groups Betti

theorem SkeletonReady.assemblyStep [Geo.Comparison] [ArtinKit]
    [ArchReady] (et : EtReady) (pre : PreExistence) :
    SkeletonReady := by
  intro _ pp _ geo t D p n _ _ Y hy
  rw [D.geometric] at hy
  obtain ⟨i,U,X,hX,hU,hY⟩ := D.natural.readable n _ _ Y hy
  apply (pre p U hU).mono
  rintro d ⟨S,f,hs⟩
  obtain ⟨r⟩ := ArchReady.get f.toWeak (periodFactor_of_reads D.tate)
  obtain ⟨g⟩ := et f.toWeak r
  exact ⟨S,r,g,D.sys r,f,
    D.geometric_sys r f.stable, D.realizes r g, D.spots r f g,
    (hY.tateTwist ..).trans (hs.of_reads (hX.tateTwist D.tate _) (D.reads r))⟩

end OAI.NumberTheory.Transcendence.MumfordTate.M
