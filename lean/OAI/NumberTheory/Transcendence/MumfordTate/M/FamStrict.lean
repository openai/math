module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.FamLog
import OAI.NumberTheory.Transcendence.Geo.Ncf.Strict

/-! # Strict base change on measuring charts -/

public section

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.NcfLine

variable {R R' : Type} [CommRing R] [CommRing R'] {f : R →+* R'}
variable {J ι : Type} [SmallCategory J] [Fintype ι]
variable (C : NcfLine J ι R) (c : MeasuringChart C.s C.D)

lemma chartCartLog_isBC : (C.chartCartLog c).IsBC :=
  C.ncf.logMatch_isBC _ _ c.divisor (fun _ _ => rfl)

variable {C c} {C' : NcfLine J ι R'} {c' : MeasuringChart C'.s C'.D}
variable (a : C'.Cart f C)

lemma Cart.log_isBC : a.log.IsBC :=
  C.ncf.logMatch_isBC _ _ a.comap a.comapV

lemma Cart.chartLog_isBC (e : c'.Cast f a.hom c) :
    (a.chartLog e).IsBC :=
  (C.ncf_chart c).logMatch_isBC _ _ e.comap_baseIdeal (a.comap_chartV e)

end OAI.NumberTheory.Transcendence.MumfordTate.M.NcfLine
