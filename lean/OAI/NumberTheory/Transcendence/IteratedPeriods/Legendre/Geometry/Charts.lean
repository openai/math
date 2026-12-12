module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.LegendreCharts
public import OAI.NumberTheory.Transcendence.IteratedPeriods.FamilyCalibration

/-!
# Geometric Legendre charts

A fixed algebraic de Rham frame identifies comparison germs and the connection
for the Legendre family on the punctured line.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre.Geometry

open Modularity

open MvPolynomial in
def line : RationalPrincipalOpen Unit where
  poly := X () * (X () - 1)
  ne_zero := by
    intro h
    have := congrArg (eval (fun _ => 2)) h
    norm_num at this

abbrev R := line.R
abbrev t := line.coordinate ()

def curve : WeierstrassCurve R :=
  ⟨0, -(1+t), 0, t, 0⟩

lemma unit : IsUnit (t * (t - 1)) := by
  have : IsUnit (algebraMap _ R line.poly) := IsLocalization.Away.algebraMap_isUnit _
  change IsUnit (algebraMap _ R
    (MvPolynomial.X () * (MvPolynomial.X () - 1) : MvPolynomial _ ℚ)) at this
  rw [map_mul, map_sub, map_one] at this
  exact this

open WeierstrassCurve in
def E : EC R := @EC.mk _ _ curve ⟨by
  have : curve.Δ = 16 * (t * (t - 1))^2 := by
    simp only [curve, Δ, b₂, b₄, b₆, b₈]
    ring
  rw [this, ← map_ofNat (algebraMap ℚ R)]
  exact ((isUnit_iff_ne_zero.mpr (by norm_num)).map _).mul (unit.pow _)⟩

open WeierstrassCurve MvPolynomial in
theorem equation :
    E.toProjective.polynomial = X 1 ^ 2 * X 2 - X 0 * (X 0 - X 2) * (X 0 - C t * X 2) := by
  simp only [E, curve, toProjective, Projective.polynomial, map_zero, map_neg, map_add, map_one]
  ring

def F : CohomologyFamily line where
  cell := Cell.single E.scheme
  d := 1
  good := {
    smooth := fun _ => inferInstanceAs (AlgebraicGeometry.Smooth E.scheme.π)
    projective := fun _ => inferInstanceAs (AlgebraicGeometry.IsProjective E.scheme.π) }

abbrev Frame := F.Frame (Fin 2)
abbrev Patch := F.Patch (Fin 2)
abbrev place (z : ℂ) : Unit → ℂ := fun _ => z

lemma good (z : ℂ) : place z ∈ line.domain ↔ IsSmoothParameter z := by
  rw [line.mem_domain]
  simp [line, IsSmoothParameter, place, sub_eq_zero]

/-- Comparison matrix as a function of the Legendre parameter. -/
abbrev familyC (e : Frame) {U} (s : Patch U) (z : ℂ) : Mat := ((s.comparisonFamily e).comparison (place z)).val

open Filter Topology

/-- Agreement of comparison germs and connections in a given frame. -/
structure ChartModel (e : Frame) : Prop where
  branch {U} (s : Patch U) :
    ∃ B : ComparisonBranch, B.dom = place ⁻¹' U ∧ B.comparisonMatrix = familyC e s
  germs (B : ComparisonBranch) (z) (hz : z ∈ B.dom) :
    ∃ U, place z ∈ U ∧ ∃ s : Patch U, B.comparisonMatrix =ᶠ[𝓝 z] familyC e s
  connection (x : line.domain) :
    connectionAt (x.val ()) = (F.connection e ()).map (line.evaluate x)

/-- Calibration, variation and geometric equivalence. -/
structure CalibrationDictionary : Prop where
  markings : ComparisonCharts
  cal : CalibratedFamily F
  varies : Varies F (Fin 2)
  frame : ∃ e : Frame, ChartModel e

end OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre.Geometry
