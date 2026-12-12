module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.FamBaseChange
public import OAI.NumberTheory.Transcendence.Geo.Ncf.Log

/-! # Log families along the measuring line -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

open LogSch LogFam

variable {R R' : Type} [CommRing R] [CommRing R'] {f : R →+* R'}

namespace MeasuringChart

variable {S S' : Scheme.{0}} {s : S ⟶ Sp R} {D : S.IdealSheafData}
variable (c : MeasuringChart s D)

abbrev baseIdeal := Sp.ideal (Ideal.span {c.d})
abbrev baseLog := ofOne c.baseIdeal

abbrev incLog : c.baseLog ⟶ ofOne D := ofOneMatch c.inc c.divisor

lemma regular_of_inc (x : Sp R[X]) (h : c.inc x ∉ D.support) :
    x ∉ c.baseIdeal.support := by
  unfold baseIdeal
  rw [← c.divisor, Scheme.IdealSheafData.support_comap]
  exact h

variable {c} {s' : S' ⟶ Sp R'} {D' : S'.IdealSheafData}
variable {c' : MeasuringChart s' D'} {j : S' ⟶ S}

lemma Cast.comap_baseIdeal (e : c'.Cast f j c) :
    c.baseIdeal.comap (Sp.map (mapRingHom f)) = c'.baseIdeal := by
  unfold baseIdeal
  rw [Sp.comap_ideal, Ideal.map_span, Set.image_singleton, ← e.d_map]; rfl

abbrev Cast.mapLog (e : c'.Cast f j c) : c'.baseLog ⟶ c.baseLog :=
  ofOneMatch _ e.comap_baseIdeal

end MeasuringChart

abbrev LineGeometry.baseLog (L : LineGeometry R) := ofOne L.D

abbrev LineGeometry.Cart.mapBaseLog {L : LineGeometry R} {L' : LineGeometry R'}
    (a : L'.Cart f L) : L'.baseLog ⟶ L.baseLog :=
  ofOneMatch _ a.comap

namespace NcfLine

variable {J ι : Type} [SmallCategory J] [Fintype ι]
variable (C : NcfLine J ι R) (c : MeasuringChart C.s C.D)

abbrev log : J ⥤ LogFam C.baseLog := C.ncf.log

abbrev chartLog : J ⥤ LogFam c.baseLog := (C.ncf_chart c).log

abbrev chartCartLog : DMap (C.chartLog c) C.log c.incLog :=
  C.ncf.logMatch _ (C.chartCart c) c.divisor (fun _ _ => rfl)

variable {C c} {C' : NcfLine J ι R'} {c' : MeasuringChart C'.s C'.D}
variable (a : C'.Cart f C)

abbrev Cart.log : DMap C'.log C.log a.mapBaseLog :=
  C.ncf.logMatch _ a.cart a.comap a.comapV

abbrev Cart.chartLog (e : c'.Cast f a.hom c) :
    DMap (C'.chartLog c') (C.chartLog c) e.mapLog :=
  (C.ncf_chart c).logMatch _ (a.chart e) e.comap_baseIdeal (a.comap_chartV e)

end NcfLine

end OAI.NumberTheory.Transcendence.MumfordTate.M
