module

public import OAI.NumberTheory.Transcendence.Geo.TopSite.Local
public import OAI.NumberTheory.Transcendence.Geo.Topos.Diagram
public import Mathlib.Topology.Category.TopCat.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence


/-- The site of opens as a diagram indexed by spaces. -/
abbrev topSites : Sites TopCat.{0} where
  obj X := TopSite X
  map f := TopSite.map f.hom
  map_id _ := TopSite.map_id
  map_comp _ _ := TopSite.map_comp _ _

end OAI.NumberTheory.Transcendence
