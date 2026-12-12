module

public import OAI.NumberTheory.Transcendence.Geo.Scheme.Sheaf
public import OAI.NumberTheory.Transcendence.Geo.Topos.Diagram

/-! The diagram of Zariski sites. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence

abbrev zarSites : Sites Scheme.{0} where
  obj X := TopSite X
  map f := TopSite.map f.cts
  map_id _ := TopSite.geom_ext fun _ => rfl
  map_comp _ _ := TopSite.geom_ext fun _ => rfl

lemma zarSites_map {X Y : Scheme.{0}} (f : X ⟶ Y) :
    zarSites.map f = TopSite.map f.cts := rfl

end OAI.NumberTheory.Transcendence
