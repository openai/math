module
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Clutch
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Payroll

/-! Checking bare booking over the exact warranty of Frame. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Exposure
open ArithmeticIntersections Arith Solo Supply Author

section
variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]
  {W : Palace S} [W.Installed]

/-- For ActVisit, on the donor tape in bare Frame syntax.
Take `b` an album qualifying there. -/
theorem booking (P : Pulp W) (v : P.Viable)
    (h : (W.act P.p P.e).Warranty W.shop P.l (W.fleet P.p))
    {I : Type} {U : UFrame I} {F : Face} {d : Deck U} {n w} (r : P.ActDeck F d n w)
    (b : Album h.tape U) :
    h.plate = P.plate P.pol ∧
    b.run.years = (P.film P.pol).years (fun _ => b.W) ∧
    (P.clutch b d n).Lane F ∧
    (∀ (border : Legend.Patch P.l) (z : (P.clutch b d n).Photo), z.g = F →
      z.stage.Active border P.t z.j → z.Admitted border) := by
  refine ⟨rfl, rfl, r.lane v.toFits b, fun border z e => ?_⟩
  subst F
  exact r.payPhoto v.toFits b z border

omit [W.Installed] in
/-- Get the album for bare booking at any prescribed hours. -/
theorem booked [Payroll W] (dnr : Donor W) {I : Type} {U : UFrame I}
    (z : Hours U) :
    let b : Album dnr.tape U := dnr.slot.album z
    b.H = W.fleet dnr.p ∧ b.Range ∧ b.W = z.W :=
  ⟨rfl, dnr.slot.range z, rfl⟩

end

/-- To prescribe a short aperture, under the width condition of `byCI`. -/
theorem hour {I : Type} (U : UFrame I) [U.CI] (v : ℝ) (g) :
    (Hours.byCI U v g).W = v := rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Exposure
