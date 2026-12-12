module

public import OAI.NumberTheory.Transcendence.MixedTate.Nori.Mark
public import OAI.NumberTheory.Transcendence.Geo.An.Basic
import OAI.NumberTheory.Transcendence.Geo.An.Separated

public section
namespace AlgebraicGeometry.SFT

variable (S : Scheme.{0}) (ι : Type) [Finite ι]

instance {R : Type} [CommRing R] [IsLocalRing R] (s : S.pt R) :
    Finite ((markObj S ι).pt s) :=
  Finite.of_equiv ι (markPt s ι)

instance (s : S.pt ℂ) : DiscreteTopology ((markObj S ι).pt s) := by
  have : T2Space ((markObj S ι).pt s) := inferInstanceAs (T2Space ((markObj S ι).π.An s))
  exact Finite.instDiscreteTopology

end AlgebraicGeometry.SFT
