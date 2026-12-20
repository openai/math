/- Changed for OAI.NumberTheory.EllipticRank: new station extension. -/
module
public import OAI.NumberTheory.EllipticRank.Dense.Grid
public import OAI.NumberTheory.RankCircuits.Flags.ViewCompact

public import OAI.NumberTheory.RankCircuits.Rectangle.Pages
public import OAI.NumberTheory.RankCircuits.NSA.Pocket
public import OAI.NumberTheory.RankCircuits.HX.Compact

public import OAI.NumberTheory.RankCircuits.Rectangle.Solvent

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

/-- Remaining station properties. -/
structure Anchorage (z : Factory) : Prop where
  solvent : z.Solvent
  pocket : z.G.Pocket

/-- Station for downstream use. -/
structure Station extends Factory where
  anchor : Anchorage toFactory
  grid : GridAction toFactory.toSheets

instance Station.pocket (z : Station) : z.G.Pocket := z.anchor.pocket
instance Station.compact (z : Station) : z.C.Compact :=
  { toFullStock := z.anchor.solvent.stock }

instance Station.box (z : Station) (g : NSA.Scale) [Fact (g < z.G)] :
    Arena.BoxCompact (z.C.views g) :=
  { toBoxStock := z.C.view_stock Fact.out }

example (z : Station) : z.G.Pocket := inferInstance
example (z : Station) : z.C.Compact := inferInstance

instance Station.warm (z : Station) : z.H.Wealth := z.anchor.solvent.warm

namespace Station
open NSA
set_option synthInstance.maxSize 4096

@[rich] theorem penalty_height (z : Station) {I : NSA.Obj.{3}}
    {A : I → z.sigX.Wire} {U : ∀ i, z.C.Zone (A i)} :
    Petit A → Richly U → Penalty (fun i => z.height (U i)) :=
  z.anchor.solvent.height

@[rich] theorem rich_red₂ (z : Station) {I : NSA.Obj.{3}}
    {A : I → z.sigX.Wire} {U : ∀ i, z.C.Zone (A i)} {p : I → HPrime} :
    Petit A → Richly U → Petit p → Richly (fun i => z.red₂ (p i) (U i)) :=
  z.anchor.solvent.red₂

end Station
end OAI.NumberTheory.RankCircuits.Square
