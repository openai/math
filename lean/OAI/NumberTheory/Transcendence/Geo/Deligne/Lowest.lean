module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.Weight
public import OAI.NumberTheory.Transcendence.Geo.Betti.Wrapper

/-!
# Lowest weight

Assembly node `Geo.Lowest`. The weight filtration up to weight i on
`H^i` of a smooth quasi-projective variety contains no new classes
after removing a closed subset. And on an interior, it equals the
image of the cohomology of the compactification.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Geo

open Cell

class Lowest : Prop where
  sn {K : Type} [Field K] (s : K →+* ℂ) (B : SNC K)
    (k : Type) [Field k] [CharZero k] (i : ℤ) :
    (single B.U).W s k i i =
      LinearMap.range (pullB (Sp.pt s) k i (singleMap B.j))
  qp {K : Type} [Field K] (s : K →+* ℂ) {X U : SchFT K}
    [Smooth X.π] [IsQuasiProjective X.π]
    (j : U ⟶ X) [IsOpenImmersion j.hom]
    (k : Type) [Field k] [CharZero k] (i : ℤ) :
    (single U).W s k i i ≤
      LinearMap.range (pullB (Sp.pt s) k i (singleMap j))

end OAI.NumberTheory.Transcendence.Geo
