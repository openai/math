module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Deal
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Clear
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Wh
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.FanMap.Tailor

/-!
# Recital at one sample

A reading by the record formula at a sampled offset.
Uses X-to-Y group coordinates. In Y asks for clearance for a
translated pulse, and for ψ on **some**
records for it to obey b + t^m / m! * d, with reading -sqrt(v)*d.
Unbounded rational orders suffice.

We'll also allow sampling changing with scale; `Heard` is the basic
hearing of the affine law at one test.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

set_option autoImplicit false

open ArithmeticIntersections Arith Supply Solo Pair Pair.Illum Exchange Exchange.Borealis

open DG
open scoped Ac

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}
variable [Reamp.{0}] [Serre.Available.{0}] {I : Type}

namespace Station

variable {U : UFrame I} (H : Station W U)

/-- √(reference volume), in the normalization of κ. -/
def factor : ℝ := Real.sqrt (S.clock.vol H.P.offset)

lemma factor_pos : 0 < H.factor :=
  Real.sqrt_pos.mpr (S.clock.vol_pos H.P.offset)

open Filter

variable [VelocityKit.{0}] [Db.Law]

variable (D : Daylight S) (r : Wall.Reservoir)
  (p : H.Pulse) {c : Seal.Mode} {e : H.spool}
  (y : H.Y c e) (ψ : y.hall.cat → ℂ)

def Heard (b d : ℂ) (t : ℚ) : Prop :=
  ∃ Z, (∃ f, Oriel.Wh (H.P.seat.lights p.o I) U H.G H.a H.recd c c y.O.root t (B := Z) f) ∧
    ψ Z = b + (t : ℂ)^H.m / H.m.factorial * d

/-- Interpretation of the reading `L` at sampled offset `g`. -/
def Recital (g : Offset S.n k) (L : ℂ) : Prop :=
  ∃ q : H.Pulse, H.Clear D r false q ∧ p.v.ShiftsTo q.v g ∧
    ∃ b d : ℂ, L = -(H.factor : ℂ) * d ∧
      ∃ᶠ t : ℚ in atTop, H.Heard q y ψ b d t

end Station
end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
