module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Serves
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Deal
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EmissionBare
public import OAI.NumberTheory.Langlands.LatticeModifications.EmissionDispatch
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Doorway
public import OAI.NumberTheory.Langlands.ChargePull
public import OAI.NumberTheory.Langlands.LatticeModifications.Single.Footprint

/-!
# Station supply comparison, same palette

From a pure earlier station to one on the same appointment and shape,
but supplied from a larger palette. (Here neither station has to be pure;
e.g. compare a pure card to a mixed one, at a common narrow palette.)
Use cards with nested shapes and distinct names, at the same tempo.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

open ArithmeticIntersections Arith Supply Solo Single Pair DG _root_.CategoryTheory Emission

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}] [Db.Law]
  {W : Palace S} {I : Type} {U : UFrame I}

namespace Station

variable (K : Station W U)

abbrev Pad := (K.P.seat.script.theme I).Pad U

abbrev padApt (i : K.Pad) :=
  (K.p.patch I).Apt K.θ.pair.face K.P.face i

structure Border (i : K.Pad) : Prop where
  pal : i.pal ⊆ K.i.pal
  tempo : i.tempo = K.i.tempo
  name : i.name ≠ K.i.name

abbrev padSheets (i : K.Pad) :=
  Cuisine.Recipe U ((K.P.seat.years I).lamp i.data) (Anchor.Plaque S)

abbrev repad (i : K.Pad) (q : K.padSheets i) : Station W U :=
  { K with i := i, r := q }

/-- Comparison arrow, from the repadded station to K. -/
abbrev approach (i : K.Pad) (c : Seal.Mode) (A : Face) :=
  (bareDepot _ c).walk (K.star.years I) (K.p.patch I) A K.P.face i K.i

structure Joined (i : K.Pad) (q : K.padSheets i) (c : Seal.Mode)
    (C : Worth.Patch S) : Prop where
  isoY : IsIso (K.approach i c K.G)
  isoX : IsIso (K.approach i c K.F)
  footprint {e : K.spool} (y' : (K.repad i q).Y c e) (x' : (K.repad i q).X c e)
      (y : K.Y c e) (x : K.X c e) :
    Footprint y' x' y x (K.approach i c K.G) (K.approach i c K.F)
      ((K.repad i q).dealAt C.area y' x') (K.dealAt C.area y x)
  color {e : K.spool} (y' : (K.repad i q).Y c e) (x' : (K.repad i q).X c e)
      (y : K.Y c e) (x : K.X c e) {ψ χ} :
    Deal.Lit K.bank y.hall ψ → Deal.Lit K.bank x.hall χ →
    Deal.Lit K.bank y'.hall ((K.approach i c K.G).pull ψ) →
    Deal.Lit K.bank x'.hall ((K.approach i c K.F).pull χ) →
    ∀ ω, ((K.repad i q).dealAt C.area y' x').color K.bank ω
      ((K.approach i c K.G).pull ψ) ((K.approach i c K.F).pull χ) =
      (K.dealAt C.area y x).color K.bank ω ψ χ

end Station

/-- Pure–merged card compatibility.
The comparison path uses only walks between pads in one station geometry. -/
structure Quilt (W : Palace S) (r : Wall.Reservoir) (D : Daylight S) : Prop where
  serves {I : Type} {U : UFrame I} {K : Station W U} {C : Worth.Patch S}
      {i} :
    K.Serves D r C → K.Border i → K.padApt i →
      ∃ q, (K.repad i q).Serves D r C
  joined {I : Type} {U : UFrame I} {K : Station W U} {C : Worth.Patch S}
      {i q} {c : Seal.Mode} :
    K.Serves D r C → K.Border i → (K.repad i q).Serves D r C → c.up →
      K.Joined i q c C

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
