module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Mail
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Season
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Glacier.Beat

/-!
# Enlarged pairing through Era mail

The actual bill: complex bilinear, whose meaning is the subject of authenticity warrants.

The exchange is simply the Season exchange; we include the invocation here for ease
of statement verification, and also connect sample vocabularies for record activation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Enlarge

set_option autoImplicit false

open ArithmeticIntersections Arith Supply Solo Pair Pair.Illum Exchange Exchange.Borealis Plaza
open DG
open scoped Ac

def Mail.line {ι : Type} {L : Lab ι} {V : L.Venue} (m : Mail V) :
    (m.room.C.Obj → ℂ) →ₗ[ℂ] V.C.Obj → ℂ where
  toFun := m.restrict
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}
variable [Reamp.{0}] [Serre.Available.{0}] {I : Type}
variable [Db.Law] {U : UFrame I} (H : Plaza.Station W U)
  {c : Seal.Mode} {e : H.spool} (x : H.X c e) (y : H.Y c e)
  (X : Mail x.O.venue) (Y : Mail y.O.venue)

def pairing [HaveLocale] (area : Anchor.Plaque S → ℝ) (Ω : Anchor.Plaque S) :
    (X.room.C.Obj → ℂ) →ₗ[ℂ] (Y.room.C.Obj → ℂ) →ₗ[ℂ] ℂ :=
  let b := (H.dealAt area y x).color H.bank (reverse H.P.l Ω)
  ((b.comp Y.line).flip).comp X.line

theorem pairing_eq [HaveLocale] (area : Anchor.Plaque S → ℝ) (Ω : Anchor.Plaque S)
    (χ : X.room.C.Obj → ℂ) (ψ : Y.room.C.Obj → ℂ) :
    pairing H x y X Y area Ω χ ψ =
    (H.dealAt area y x).color H.bank (reverse H.P.l Ω) (Y.restrict ψ) (X.restrict χ) :=
  rfl

variable [VelocityKit.{0}] {D : Daylight S} {r : Wall.Reservoir}

open Glacier _root_.MeasureTheory

local notation "μ" => Offset.Haar S.n k S.b

theorem exchange [HaveLocale]
    {area : Anchor.Plaque S → ℝ} {Allows : Anchor.Plaque S → Prop}
    (s : H.Season D r c area Allows)
    {p : H.Pulse} {χ : X.room.C.Obj → ℂ} {ψ : Y.room.C.Obj → ℂ}
    (clear : H.Clear D r true p) (maker : H.Cast c p (X.restrict χ))
    (lit : Deal.Lit H.bank y.hall (Y.restrict ψ))
    (fee : Thrift y.O.venue.P H.m (cr (Y.restrict ψ)))
    (fee' : Thrift y.O.venue.P H.m (ci (Y.restrict ψ)))
    {Ω L} (reader : H.Reader D r p y (Y.restrict ψ) Ω L) (yes : Allows (reverse H.P.l Ω))
    {E : Set (Offset S.n k)} (ae : E =ᵐ[μ] (Ω : Set (Offset S.n k))) :
    pairing H x y X Y area Ω χ ψ = H.κ * ∫ g in E, L g ∂μ :=
  s.exchange y x clear maker lit fee fee' reader yes ae

omit [VelocityKit] in
/-- Attach quote activations to any reading (also in Era without enlargement). -/
theorem heard_iff_quote (q : H.Pulse) (ψ : y.hall.cat → ℂ) (b d : ℂ) (t : ℚ) :
    H.Heard q y ψ b d t ↔
      Quote (H.P.seat.lights q.o I) U H.G H.a H.recd c y.O.root ψ t
        (b + (t : ℂ)^H.m / H.m.factorial * d - ψ (y.O.gen.obj y.O.root)) := by
  constructor
  · rintro ⟨Z, ⟨f, h⟩, e⟩
    exact ⟨Z, f, h, congrArg (· - ψ (y.O.gen.obj y.O.root)) e⟩
  · rintro ⟨Z, f, h, e⟩
    exact ⟨Z, ⟨f, h⟩, sub_left_inj.mp e⟩

end Enlarge

end OAI.NumberTheory.Langlands.LatticeModifications
