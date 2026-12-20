module
public import OAI.NumberTheory.RankCircuits.Rectangle.Boot
public import OAI.NumberTheory.RankCircuits.Rich.Wealth

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA
set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- Input for final station compactness & optimizer arguments. -/
structure Chassis.Solvent (z : Chassis) : Prop where
  stock : z.C.FullStock
  warm : z.H.Wealth
  height {I : NSA.Obj.{3}} {A : I → z.sigX.Wire} {U : ∀ i, z.C.Zone (A i)} :
    Petit A → Richly U → Penalty (fun i => z.height (U i))
  red₂ {I : NSA.Obj.{3}} {A : I → z.sigX.Wire} {U : ∀ i, z.C.Zone (A i)} {p : I → HPrime} :
    Petit A → Richly U → Petit p → Richly (fun i => z.red₂ (p i) (U i))

end OAI.NumberTheory.RankCircuits.Square
