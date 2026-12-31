module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Clear
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Deal
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Glacier.Loyal
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Glacier.Beat
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.FanMap.Tailor

/-!
# The reading condition for a stationary exchange

`Reads` asks for a continuous reading for the Y charge.
Uses samples, even dynamic in scale. No pulse clearance needed
besides at actual samples. Closure points tested approximately.
`Beat` allows differences between two scales wide apart, thus
insensitive to an affine intercept even without uniform bounds
across samples.

The group coordinates here (and for the marketplace) are offsets
**from Y to X**, thus request an inverse displacement.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

set_option autoImplicit false

open DG
open scoped Ac
open ArithmeticIntersections Arith Supply Solo Pair Pair.Illum Exchange Exchange.Borealis

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}
variable [Reamp.{0}] [Serre.Available.{0}] {I : Type}
variable [Db.Law]
variable [VelocityKit.{0}]

open Exchange.Glacier

namespace Station

open scoped _root_.Topology

variable {U : UFrame I} (H : Station W U)

def Reads (D : Daylight S) (r : Wall.Reservoir)
    (p : H.Pulse) {c : Seal.Mode} {e : H.spool}
    (y : H.Y c e) (ψ : y.hall.cat → ℂ)
    (a : ℝ) (Ω : Anchor.Plaque S) (L : Offset S.n k → ℂ) : Prop :=
  ContinuousOn L (closure (Ω : Set (Offset S.n k))) ∧
  ∀ g ∈ closure (Ω : Set (Offset S.n k)), ∀ V ∈ 𝓝 (g, L g), ∀ ε : ℝ, 0 < ε →
    ∃ h q, H.Clear D r false q ∧ p.v.ShiftsTo q.v h⁻¹ ∧
      ∃ v, Beat (H.P.seat.lights q.o I) U H.G H.a H.recd c y.O.root H.m ψ ε v ∧
        (h, ((a * H.m.factorial : ℝ) : ℂ) * v) ∈ V

end Station
end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
