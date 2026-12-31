module

public import OAI.NumberTheory.Langlands.LatticeModifications.Profile.Chart
public import OAI.NumberTheory.Langlands.LatticeModifications.Marker

/-!
# Marker polynomial chart conclusion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open AG

variable {n : ℕ} {E : Type} {P : Profile n E} {a : Mosaic P.word}
  {k : Type} [CommRing k]

def Profile.Marker.Fits (z : P.Marker a k) (s : P.Chart a k) : Prop :=
  ∀ (A : CommAlgCat.{0} k) [IsLocalRing A],
    s.troupe (algebraMap k A) = Set.range (z.ι.app (A := A))

class Rialto.AtlasAPI : Prop where
  marker {n : ℕ} {E : Type} {P : Profile n E} {a : Mosaic P.word} {k : Type} [CommRing k]
    [IsDomain k] [IsPrincipalIdealRing k] (z : P.Marker a k) :
    ∃ s, z.Fits s ∧ s.Proper

lemma Profile.Marker.has_chart [Rialto.AtlasAPI]
    [IsDomain k] [IsPrincipalIdealRing k] (z : P.Marker a k) :
    ∃ s, z.Fits s ∧ s.Proper := Rialto.AtlasAPI.marker z

end OAI.NumberTheory.Langlands.LatticeModifications
