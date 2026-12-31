module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Vineyard.Site
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay
public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.Globe
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.ZephyrMark
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Core
public import OAI.NumberTheory.Langlands.LatticeModifications.Poster

/-!
# Header for a stationary exchange

Used toward §101. This groups notation; no validity criterion here.

* The years used by the appointment (`P.seat.years`) definitionally
  come from a `Starlight` (`H.star`).
* Our X-slot is the **right** slot. We'll read a fan by displacing it
  into the Y-slot on the **left**.
* A `Pulse` is fan data and cut data (`Opals`) for one slot; it can vary
  independently of the header.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

set_option autoImplicit false

open ArithmeticIntersections Arith Supply Solo

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}

/-- A fan together with cut data at a seat. -/
structure Pulse (x : Seat W) where
  v : S.FanMap
  o : x.Opals

variable [Reamp.{0}] [Serre.Available.{0}] {I : Type}

/-- Header. We'll use both the geometric slot calibration and the rank
apparatus (pad, mask kernel recipe). -/
structure Station (W : Palace S) (U : UFrame I) where
  P : Stay W
  g : Rise P.l Unit
  site : Vineyard g
  i : (P.seat.script.theme I).Pad U
  r : Cuisine.Recipe U ((P.seat.years I).lamp i.data) (Anchor.Plaque S)

namespace Station

variable {U : UFrame I} (H : Station W U)

abbrev t := H.site.t
abbrev θ := H.site.θ
abbrev K := H.site.K
abbrev salon := H.site.salon
abbrev a := H.site.a
abbrev σ := H.site.σ
abbrev G := H.site.G
abbrev F := H.site.F
abbrev m := H.site.m

abbrev κ := S.clock.kappa H.P.offset H.θ.w

abbrev p := H.P.pulp H.t

abbrev star := W.hall.globe H.P.seat.dress

abbrev recd := H.i.data

/-- Same recipe seen through `star`. -/
abbrev recipe : Cuisine.Recipe U ((H.star.years I).lamp H.recd) (Anchor.Plaque S) :=
  H.r

abbrev Pulse := Plaza.Pulse H.P.seat

end Station
end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
