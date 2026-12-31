module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.PrizePrice
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Clear
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Open
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Lace
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Baste
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Site.Sides

/-!
# Invariance under kernel directions on both sides of the BP formula
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station
open _root_.Filter

open ArithmeticIntersections Arith Supply Solo Wall XP Filigree
set_option autoImplicit false

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S}

variable {I : Type} {U : UFrame I} (H : Station W U)

variable {H} [W.Installed] {D : Daylight S} {r : Reservoir} {c : Census}
  {d : Diadem H.g} {κ : Crown d} {X : H.Pulse}
  {J : Type} {V : UFrame J} {b : U.Branch V} {w : J → ℝ}

theorem Site.silenceX (lace : Lace W c) (baste : Baste W D r)
    (s : H.Site D r) (top : H.Top c d κ) (far : b.Far w)
    (clear : H.Clear D r true X)
    (mode : Seal.Mode) {z}
    (hz : (H.p.gauge (beta H.g) H.F).width z = 0) :
    (((H.P.seat.years I).scene U H.F H.recd).sec mode).P.Silent z ∧
    ((H.P.seat.lights X.o I).gadget U H.F H.a H.recd mode).V.P.Silent (duo z 0) :=
  have hz' := (H.p.gauge_width_zero _ _ _).mp hz
  ⟨(lace.rank top mode far s.fitsX).nominal κ hz',
    baste.rank s.viable (s.rank_side true).ne clear s.range_a far s.fitsX mode hz'⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station
