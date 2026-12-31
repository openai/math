module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Inner

/-!
# A rich palette, possibly outside the pad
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

structure Outer (D : Daylight S) (F' : Face) (K' : Set S.clock.Color) : Prop where
  sub : H.F ⊆ F'
  broad : F' ⊆ H.P.face
  cove : Moray.Cove H.g K' H.t F' H.θ.pair.y
  lt : H.a < H.salon.pantry.rate D K'
  wide : H.p.CoversPanel F'

structure Proxy (F' : Face) (j : H.p.SeatPad U) : Prop where
  fit : (H.p.patch I).Fits ⊤ F' H.P.face j
  le : H.i.tempo ≤ j.tempo

variable {H} {D : Daylight S} {r : Reservoir} {F' : Face} {K' : Set S.clock.Color}

lemma Inner.outer (i : H.Inner D F' K') (s : H.Site D r) : H.Outer D F' K' :=
  ⟨i.sub, i.pad.trans s.apt.pal.2, i.cove, i.lt, i.wide⟩

namespace Outer

variable (i : H.Outer D F' K') (s : H.Site D r)

include i s

lemma gate : H.salon.pantry.Gate r K' H.t F' H.θ.pair.y :=
  ⟨i.cove, (s.gate_side true).valid⟩

lemma range : H.a ∈ Set.Ioo 0 (H.salon.pantry.rate D K') :=
  ⟨s.range_a.1, i.lt⟩

omit s in
lemma brief {c d κ} (top : H.Top c d κ) :
    H.p.Brief (Filigree.beta H.g) F' H.θ.pair.y κ c :=
  ⟨top.viable, i.broad, top.ordinary,
    i.cove.slots, i.cove.pins, top.cut, top.fits, top.accept⟩

end Outer


end OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station
