module

public import OAI.NumberTheory.Transcendence.MixedTate.Nori.Curve
public import OAI.NumberTheory.Transcendence.Geo.Betti.PullH

/-! # Shrinking smooth curves -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MixedTate

open CategoryTheory AlgebraicGeometry Betti

/-- Two cohomological facts about affine smooth curves. -/
class AffineCurves : Prop where
  vanish {X : SchFT qbar} (h : IsCurve X) [IsAffine X.X] {i : ℤ} (hi : 1 < i) :
    Subsingleton (cohom ℚ (X.pt qfiber) i)
  inj {U X : SchFT qbar} (h : IsCurve X) [Nonempty U.X] (j : U ⟶ X)
      [IsOpenImmersion j.hom] :
    Function.Injective (pullH ℚ (j.an qfiber) 1)

end OAI.NumberTheory.Transcendence.MixedTate
