module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tags.Map
public import OAI.NumberTheory.Langlands.LatticeModifications.Tags.Framed

/-! # Base change of framed strings -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tags

open Profile

variable {n : ℕ} {E : Type} {P : Profile n E}
  {A R : Type} [CommRing A] [CommRing R] [Algebra A R]
  {B S C T : Type}
  [CommRing B] [CommRing S] [Algebra B S]
  [CommRing C] [CommRing T] [Algebra C T]
  {D : Tags P A R} {D' : Tags P B S} {D'' : Tags P C T}

namespace Hom

variable (f : Hom D D')

lemma data_square (v : P.VertexData A) :
    VertexData.map f.ambient (VertexData.map (algebraMap A R) v) =
    VertexData.map (algebraMap B S) (VertexData.map f.base v) :=
  VertexData.ext (fun _ => Coset.shiftMap_map _ _ _ f.square _)
    (Coset.shiftMap_map _ _ _ f.square _)

lemma map_trip (v : P.VertexData A) :
    Gauge.map f.ambient (D.trip v) = D'.trip (VertexData.map f.base v) := by
  rw [trip, trip, VertexData.map_trip, f.data_square, funext (f.z)]

end Hom

namespace Framed

def map (f : Hom D D') (x : D.Framed) : D'.Framed where
  data := VertexData.map f.base x.data
  close := Gauge.map f.ambient x.close
  lang := by
    have := congrArg (Gauge.map f.ambient) x.lang
    rwa [map_mul, f.F, f.map_trip] at this

variable (f : Hom D D') (x : D.Framed)

lemma map_data : (map f x).data = VertexData.map f.base x.data := rfl

lemma map_close : (map f x).close = Gauge.map f.ambient x.close := rfl

lemma map_latFrame (j) :
    (map f x).latFrame j = Gauge.map f.ambient (x.latFrame j) := by
  rw [latFrame, latFrame, map_mul, f.F, VertexData.map_travel, f.data_square, funext (f.z),
    map_close, map_data]

lemma map_auxFrame (i) :
    (map f x).auxFrame i = Gauge.map f.ambient (x.auxFrame i) := by
  rw [auxFrame, auxFrame, VertexData.map_move _ D.z f.ambient (.inr i),
    f.data_square, funext (f.z), map_data]

lemma map_string :
    (map f x).string = x.string.map f := by
  apply String.ext
  · funext j
    rw [string_lat, String.map_lat, string_lat, map_latFrame]
    rfl
  · funext i
    rw [string_aux, String.map_aux, string_aux, map_auxFrame]
    rfl

lemma map_id : map (Hom.id D) x = x := rfl

lemma map_comp (g : Hom D' D'') :
    map (g.comp f) x = map g (map f x) := rfl

end Framed
end OAI.NumberTheory.Langlands.LatticeModifications.Tags
