module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Site.Sides
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Premium
import OAI.NumberTheory.Langlands.LatticeModifications.Crossing

/-!
# A rich palette on the inside of the pad
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station
open _root_.Filter

open ArithmeticIntersections Arith Supply Solo Wall
set_option autoImplicit false

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S}

variable {I : Type} {U : UFrame I} (H : Station W U)

/-- Rich X palette and clearance belt. Rate window compatible with
the working aperture. No requirement to change this station's X or
its coupon cuts. -/
structure Inner (D : Daylight S) (F' : Face) (K' : Set S.clock.Color) : Prop where
  sub : H.F ⊆ F'
  pad : F' ⊆ H.i.card.shape
  cove : Moray.Cove H.g K' H.t F' H.θ.pair.y
  lt : H.a < H.salon.pantry.rate D K'
  wide : H.p.CoversPanel F'

namespace Inner

variable {H} {D : Daylight S} {r : Reservoir} {F' : Face} {K' : Set S.clock.Color}
    (i : H.Inner D F' K') (s : H.Site D r)

include i s

lemma fit : (H.p.patch I).Fits ⊤ F' H.P.face H.i :=
  Theme.Patch.fits ⟨i.pad, s.apt.pal.2⟩
    (s.apt.valid.tempo _ (Finset.mem_singleton_self _)) s.apt.works

lemma gate : H.salon.pantry.Gate r K' H.t F' H.θ.pair.y :=
  ⟨i.cove, (s.gate_side true).valid⟩

lemma range : H.a ∈ Set.Ioo 0 (H.salon.pantry.rate D K') :=
  ⟨s.range_a.1, i.lt⟩

lemma brief {c d κ} (top : H.Top c d κ) :
    H.p.Brief (Filigree.beta H.g) F' H.θ.pair.y κ c :=
  ⟨top.viable, i.pad.trans s.apt.pal.2, top.ordinary,
    i.cove.slots, i.cove.pins, top.cut, top.fits, top.accept⟩

end Inner

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station
