module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.ArLog
public import OAI.NumberTheory.Transcendence.Geo.Deligne.SnPair

/-! Log pairs over a field. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Deep.ArPair

variable (k : Type) [Field k]

@[implicit_reducible]
def fromSn : SNC k ⥤ ArPair (RingHom.id k) where
  obj X := { X := X.U, Y := X.bar, j := X.j.hom, comm := by simp }
  map f := { left := f.U, right := f.bar, comm := f.comm_hom }
  map_id _ := ext rfl rfl
  map_comp _ _ := ext rfl rfl


lemma fromSn_left : fromSn k ⋙ left _ = SnPair.openF _ := rfl

lemma fromSn_right : fromSn k ⋙ right _ = SnPair.barF _ := rfl

abbrev snSpace :=
  SnPair.openF (Sp k) ⋙ arSpace (RingHom.id k)

abbrev snLog := fromSn k ⋙ models _

abbrev snCenters : LogCenters (snSpace k) .small (snLog k) :=
  (logCenters _).reindex (fromSn k)

lemma snCenters_inc (X : SNC k) :
    (snCenters k).inc X = X.j.hom := rfl

lemma snCenter_chart (d : LogSch.DChart (Prelog.units k).bundle (snLog k))
    (hd : ∀ X, (d.app X).geom = X.bar.π) :
    d.post (snCenters k).pl =
      (arSpace.valBase (RingHom.id k) (RingHom.id k)).chart.reindex (SnPair.openF _) :=
  (snCenters k).post_chart ((arSpace.valBase _ _).reindex _) d fun X => by
    rw [snCenters_inc, hd]
    change X.j.hom ≫ X.bar.π = (X.U.π ≫ Sp.map (RingHom.id k)) ≫ Sp.map (RingHom.id k)
    simp

end OAI.NumberTheory.Transcendence.Deep.ArPair
