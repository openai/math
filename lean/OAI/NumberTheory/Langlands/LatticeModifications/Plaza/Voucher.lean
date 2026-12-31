module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Vista
public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Gem

/-!
# Comparing composites

Additional warrant for comparisons of pads and palettes.
In each step we know the comparison arrow; would like to
identify even a composite with a single direct comparison
of this kind (`rankProxy`).

This API can be used also without a station: see
`Voucher.comp`, assuming just a brief at the last palette.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

open ArithmeticIntersections Arith Supply Solo Wall Filigree _root_.CategoryTheory

set_option autoImplicit false

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]

structure Voucher (W : Palace S) (r : Reservoir) (D : Daylight S) (cn : Census) : Prop where
  brief {I : Type} {U : UFrame I} {H : Station W U} (h : H.Site D r)
      {B : Face} (s : B = H.F ∨ B = H.G) :
      ∃ (d : Diadem H.g) (k : Crown d) (j : ℕ), H.p.Brief (beta H.g) B j k cn
  comp {P : Pulp W} {g : Rise P.l Unit} {z : g.Tags}
      {d : Diadem g} {k : Crown d} {n : ℕ} {A B C : Face}
      (e : P.Brief z C n k cn) (t : P.Thin A B) (u : P.Thin B C)
      (c : Seal.Mode) {I : Type} {U : UFrame I} {i j m : P.SeatPad U}
      (hi : (P.patch I).Fits ⊤ A P.face i)
      (hj : (P.patch I).Fits ⊤ B P.face j)
      (hm : (P.patch I).Fits ⊤ C P.face m)
      (a : i.tempo ≤ j.tempo) (b : j.tempo ≤ m.tempo) :
      P.Thin A C ∧
      P.rankProxy c A B i j ≫ P.rankProxy c B C j m =
        P.rankProxy c A C i m

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
