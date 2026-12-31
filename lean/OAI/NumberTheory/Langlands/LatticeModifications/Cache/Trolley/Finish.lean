module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Trolley.Knot
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Trolley.Hitch
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Return
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Liquid

/-!
# Journey crossings: activation
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Trolley
open _root_.CategoryTheory Filter DG Emission Cuisine Supply PIT Freight
open scoped Ac
open Stand

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
  {F : Face} {m : S.Records}
variable {I' : Type} {S' : Theme I'} {x' : Years K S'} {U' : UFrame I'}
  {F' : Face} {m' : S'.Records}
variable {G : Face} {h : Perch x U F G m} {G' : Face} {h' : Perch x' U' F' G' m'}
variable {M : Type}
variable [GeneralizedBooleanAlgebra M] {t : Trolley h M} {t' : Trolley h' M}
variable {Z : DGCat.{0}} {X : h.X ⟶ h'.X}
open Bandstand Drape

variable {L : h.Y ⟶ Z} {R : h'.Y ⟶ Z} {d : Unit → ℕ} {σ} {p : h.tX.Pencil d σ}
  {σ'} {p' : h'.tX.Pencil d σ'}

namespace ArtistS
variable {s : Scanner Z} {H : Heart} {B : Bandstand s H}
  {a : Flute h.ey U G m s.high H} {A : Tour B L a} (b : t.ArtistS A)
include b

lemma fat (hp : t.Bright p) :
    ((t.SPlane p).post L.h).Fat t.Ω s (lineHigh d) := by
  intro v
  filter_upwards [hp.high (h.node v)] with i h
  exact (b.played h).pays.fat

lemma spreads (hp : t.Bright p) :
    Spreads h.hedgeX.grove h.posGen ((t.SPlane p).post L.h) (lineHigh d) := by
  obtain ⟨r⟩ := b.root p hp
  refine ⟨⟨r.post L.h⟩,?_⟩
  intro v w e bolt
  filter_upwards [hp.high (h.node v),hp.high (h.node w)] with i hv hw
  let u := Row.mapHom (Nick.evalMap (t.hull.SAt (p.f.obj i)) (h.rawGen.map e)) L.h
  refine B.good.tight (b.played hv).pays.fat (b.played hw).pays.fat u
    ((r.post L.h).wire_iso _ bolt.1 i) ?_
  filter_upwards [b.high,(b.played hv).size,(b.played hw).size] with z hq i j
  exact i.trans ((b.value _ bolt hv hw hq).trans j.symm)

end ArtistS

namespace JourneyS

lemma lace (eq : t.Ω = t'.Ω) (m : t.Backing) (n : t'.Backing)
    (j : t.JourneyS t' X L R p p') :
    Nonempty (Lace j.k.bend (((t.SPlane p).post L.h).pre j.k.map)
      ((t'.SPlane p').post R.h) (lineHigh d)) :=
  DoseS.lace (D := j.duet) ⟨m,j.high⟩ ⟨n,j.high'⟩ j.dose.some eq

end JourneyS


lemma crossings [RoofLaw] (eq : t.Ω = t'.Ω)
    (m : t.Funded) (n : t'.Funded) (arch : Arches X) :
    t.Crossings t' X where
  S j hp prices safe := by
    have a : t.ArtistS j.duet.A := ⟨m.toBacking,j.high⟩
    obtain ⟨_,hz,_,hz',bd⟩ := arch.bounds
    obtain ⟨_,hy,_,hy',_,c,l,r⟩ := prices
    exact m.crossS n.toWoven safe _ _ hp.zero hp.pos j.k hz hz' hy hy' c bd l r
      j.duet.B.good (a.fat hp) (a.spreads hp) (j.lace eq m.toBacking n.toBacking)
  back j hp prices back rt safe := by
    have b : t'.ArtistS j.duet.D := ⟨n.toBacking,j.high'⟩
    obtain ⟨_,arch',⟨η⟩⟩ := rt
    obtain ⟨k,w⟩ := lace_back m.toBacking n.toBacking back
      (j.lace eq m.toBacking n.toBacking).some η
    obtain ⟨_,hz,_,hz',bd⟩ := arch'.bounds
    obtain ⟨_,hy,_,hy',_,c,l,r⟩ := prices
    exact (n.crossS m.toWoven safe _ _ hp.zero hp.pos k hz hz' hy hy' c bd l r
      j.duet.B.good (b.fat hp) (b.spreads hp) w).1
  T := JourneyT.cross eq m n arch
end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Trolley
