module

public import OAI.Yamabe.TorusCap.Boundary.CollarEquations
public import OAI.Yamabe.Monopole.BackgroundDefs
public import OAI.Yamabe.Monopole.OrdinaryEquation
public import OAI.Yamabe.Monopole.Operator
public import OAI.Yamabe.Manifolds.MeasuredManifold
import OAI.Yamabe.TorusCap.Boundary.CollarCompatibility
import OAI.Yamabe.TorusCap.Hexagonal.Identities
import OAI.Yamabe.Monopole.Background
import OAI.Yamabe.Manifolds.FramedBundle.Basic

namespace OAI

set_option autoImplicit false
public section

noncomputable section
namespace Yamabe.TorusCap.Boundary.Collar
open RestrictionCalculus
open Yamabe.Manifolds Yamabe.Monopole

theorem cylinderEquation_eq : cylinderEquation = Equation.ordinary 1 Hexagonal.frame :=
  Equation.ext rfl Hexagonal.geometry.lc.symm rfl

theorem good_cylinderEquation : cylinderEquation.RegularBackground 1 :=
  by rw [cylinderEquation_eq]; exact Equation.good_ordinary Bundle.regular_one Hexagonal.geometry.good

venues X EX
include EX

variable {t : Tube X Tor3} {S : FramedBundle X Tor3 SO4} {B : FramedBundle X Tor3 SpinGaugeGroup} {q : Equation X}

omit [FiniteDimensional ℝ EX] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
theorem StandardEquation.theta (h : StandardEquation t S q) (p : Cyl) (hp : p ∈ t.domain)
    (v : TangentFiber Cyl) :
    q.solderForm (t p) (diffWithin t t.domain p v) = OrthogonalAction.rot SO4 E4 (S.frame p) (Hexagonal.frameL v) := by
  have e := Equation.AgreesOn.theta h hp
  have e' := DFunLike.congr_fun e v
  change OrthogonalAction.rot SO4 E4 ((S.frame p)⁻¹) (q.solderForm (t p) (diffWithin t t.domain p v)) =
    Hexagonal.frameL v at e'
  rw [← e', map_inv]
  exact ((OrthogonalAction.rot SO4 E4 (S.frame p)).apply_symm_apply _).symm

omit EX [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX] [Model X EX]
    [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
theorem ok_rot (_ht : t.Regular) (hB : B.Compatible t) : B.rotationBundle.Compatible t :=
  hB.push SpinGaugeGroup.rot

omit EX [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX] [Model X EX]
    [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
theorem ok_ga (_ht : t.Regular) (hB : B.Compatible t) : B.gaugeAlgebraBundle.Compatible t :=
  hB.push SpinGaugeGroup.adGauge

venues L EL
include EL
venues R ER
include ER

variable {g : Glue L R X Tor3} {s : BundleGluing L R X Tor3 SO4} {b : BundleGluing L R X Tor3 SpinGaugeGroup}

section

omit EX EL ER [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX] [Model X EX]
    [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [NormedAddCommGroup EL] [NormedSpace ℝ EL]
    [FiniteDimensional ℝ EL] [Model L EL] [MeasurableSpace L] [T2Space L] [SecondCountableTopology
    L] [LocallyCompactSpace L] [BorelSpace L] [Unparameterized L] [RegularModel L ⊤] [NormedAddCommGroup ER]
    [NormedSpace ℝ ER] [FiniteDimensional ℝ ER] [Model R ER] [MeasurableSpace R] [T2Space R]
    [SecondCountableTopology R] [LocallyCompactSpace R] [BorelSpace R] [Unparameterized R] [RegularModel R ⊤]

theorem glue_ok_rot (_hg : g.Regular) (hb : b.Compatible g) : b.rotationBundle.Compatible g :=
  hb.push SpinGaugeGroup.rot

theorem glue_ok_ga (_hg : g.Regular) (hb : b.Compatible g) : b.gaugeAlgebraBundle.Compatible g :=
  hb.push SpinGaugeGroup.adGauge

end

omit EL ER [FiniteDimensional ℝ EX] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [NormedAddCommGroup EL]
    [NormedSpace ℝ EL] [FiniteDimensional ℝ EL] [Model L EL] [MeasurableSpace L] [T2Space L]
    [SecondCountableTopology L] [LocallyCompactSpace L] [BorelSpace L] [Unparameterized L] [RegularModel L ⊤]
    [NormedAddCommGroup ER] [NormedSpace ℝ ER] [FiniteDimensional ℝ ER] [Model R ER]
    [MeasurableSpace R] [T2Space R] [SecondCountableTopology R] [LocallyCompactSpace R]
    [BorelSpace R] [Unparameterized R] [RegularModel R ⊤] in
theorem GluingCompatible.whole (h : GluingCompatible g b q) : CollarCompatible g.tube b.whole q :=
  ⟨h.glue.tube, h.bundle.whole, h.validEquation, h.equation_on_collar⟩

omit ER [NormedAddCommGroup ER] [NormedSpace ℝ ER] [FiniteDimensional ℝ ER] [Model R ER] [RegularModel R ⊤]
    [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [MeasurableSpace L] [T2Space L] [SecondCountableTopology L]
    [LocallyCompactSpace L] [BorelSpace L] [Unparameterized L] [MeasurableSpace R] [T2Space R]
    [SecondCountableTopology R] [LocallyCompactSpace R] [BorelSpace R] [Unparameterized R]
    [FiniteDimensional ℝ EX] in
theorem regularBackground_leftEq (hg : g.Regular) (hs : s.Compatible g) (hq : q.RegularBackground s.whole.bundle) :
    (leftEq g s q).RegularBackground s.left.bundle :=
  (linkLeft hg hs).good hq

omit ER [FiniteDimensional ℝ EX] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [FiniteDimensional ℝ EL]
    [MeasurableSpace L] [T2Space L] [SecondCountableTopology L] [LocallyCompactSpace L]
    [BorelSpace L] [Unparameterized L] [RegularModel L ⊤] [NormedAddCommGroup ER] [NormedSpace ℝ ER]
    [FiniteDimensional ℝ ER] [TopologicalSpace R] [Space R] [Model R ER] [MeasurableSpace R]
    [T2Space R] [SecondCountableTopology R] [LocallyCompactSpace R] [BorelSpace R] [Unparameterized R] [RegularModel
    R ⊤] in
theorem leftEq_theta (g : Glue L R X Tor3) (s : BundleGluing L R X Tor3 SO4)
    (q : Equation X) (x : L) (v : TangentFiber L) :
    (leftEq g s q).solderForm x v = OrthogonalAction.rot SO4 E4 (s.identifyLeft x) (q.solderForm (g.left x) (diff g.left x v)) :=
  by rfl

omit ER [NormedAddCommGroup ER] [NormedSpace ℝ ER] [FiniteDimensional ℝ ER] [Model R ER] [RegularModel R ⊤]
    [MeasurableSpace R] [T2Space R] [SecondCountableTopology R] [LocallyCompactSpace R]
    [BorelSpace R] [Unparameterized R] [FiniteDimensional ℝ EX] [MeasurableSpace X] [T2Space X]
    [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X]
    [FiniteDimensional ℝ EL] [MeasurableSpace L] [T2Space L] [SecondCountableTopology L]
    [LocallyCompactSpace L] [BorelSpace L] [Unparameterized L] in
theorem StandardEquation.left (h : StandardEquation g.tube s.whole q) (hg : g.Regular) (hs : s.Compatible g)
    (_hq : q.RegularBackground s.whole.bundle) :
    StandardEquation g.leftTube s.left (leftEq g s q) :=
  (linkLeft hg hs).standardOnCollar h

omit [NormedAddCommGroup ER] [NormedSpace ℝ ER] [FiniteDimensional ℝ ER] [Model R ER]
    [MeasurableSpace R] [T2Space R] [SecondCountableTopology R] [LocallyCompactSpace R]
    [BorelSpace R] [Unparameterized R] [RegularModel R ⊤] [FiniteDimensional ℝ EX] [MeasurableSpace X] [T2Space X]
    [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [MeasurableSpace
    L] [T2Space L] [SecondCountableTopology L] [LocallyCompactSpace L] [BorelSpace L] [Unparameterized L] ER
    in
theorem GluingCompatible.left (h : GluingCompatible g b q) :
    CollarCompatible g.leftTube b.left (leftEq g b.rotationBundle q) := by
  have i := linkLeft h.glue (glue_ok_rot h.glue h.bundle)
  exact ⟨h.glue.regular_leftTube, h.bundle.left, i.good h.validEquation, i.standardOnCollar h.equation_on_collar⟩

omit EL [NormedAddCommGroup EL] [NormedSpace ℝ EL] [FiniteDimensional ℝ EL] [Model L EL] [RegularModel L ⊤]
    [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [MeasurableSpace L] [T2Space L] [SecondCountableTopology L]
    [LocallyCompactSpace L] [BorelSpace L] [Unparameterized L] [MeasurableSpace R] [T2Space R]
    [SecondCountableTopology R] [LocallyCompactSpace R] [BorelSpace R] [Unparameterized R]
    [FiniteDimensional ℝ EX] in
theorem regularBackground_rightEq (hg : g.Regular) (hs : s.Compatible g)
    (hq : q.RegularBackground s.whole.bundle) :
    (rightEq g s q).RegularBackground s.right.bundle :=
  (linkRight hg hs).good hq

omit EL [FiniteDimensional ℝ EX] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [NormedAddCommGroup EL]
    [NormedSpace ℝ EL] [FiniteDimensional ℝ EL] [TopologicalSpace L] [Space L] [Model L EL]
    [MeasurableSpace L] [T2Space L] [SecondCountableTopology L] [LocallyCompactSpace L]
    [BorelSpace L] [Unparameterized L] [RegularModel L ⊤] [FiniteDimensional ℝ ER] [MeasurableSpace R] [T2Space R]
    [SecondCountableTopology R] [LocallyCompactSpace R] [BorelSpace R] [Unparameterized R] [RegularModel R ⊤] in
theorem rightEq_theta (g : Glue L R X Tor3) (s : BundleGluing L R X Tor3 SO4)
    (q : Equation X) (x : R) (v : TangentFiber R) :
    (rightEq g s q).solderForm x v = OrthogonalAction.rot SO4 E4 (s.identifyRight x) (q.solderForm (g.right x) (diff g.right x v)) :=
  by rfl

omit EL [NormedAddCommGroup EL] [NormedSpace ℝ EL] [FiniteDimensional ℝ EL] [Model L EL] [RegularModel L ⊤]
    [MeasurableSpace L] [T2Space L] [SecondCountableTopology L] [LocallyCompactSpace L]
    [BorelSpace L] [Unparameterized L] [FiniteDimensional ℝ EX] [MeasurableSpace X] [T2Space X]
    [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X]
    [FiniteDimensional ℝ ER] [MeasurableSpace R] [T2Space R] [SecondCountableTopology R]
    [LocallyCompactSpace R] [BorelSpace R] [Unparameterized R] in
theorem StandardEquation.right (h : StandardEquation g.tube s.whole q) (hg : g.Regular) (hs : s.Compatible g)
    (_hq : q.RegularBackground s.whole.bundle) :
    StandardEquation g.rightTube s.right (rightEq g s q) :=
  (linkRight hg hs).standardOnCollar h

omit [NormedAddCommGroup EL] [NormedSpace ℝ EL] [FiniteDimensional ℝ EL] [Model L EL]
    [MeasurableSpace L] [T2Space L] [SecondCountableTopology L] [LocallyCompactSpace L]
    [BorelSpace L] [Unparameterized L] [RegularModel L ⊤] [FiniteDimensional ℝ EX] [MeasurableSpace X] [T2Space X]
    [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] EL
    [MeasurableSpace R] [T2Space R] [SecondCountableTopology R] [LocallyCompactSpace R]
    [BorelSpace R] [Unparameterized R] in
theorem GluingCompatible.right (h : GluingCompatible g b q) :
    CollarCompatible g.rightTube b.right (rightEq g b.rotationBundle q) := by
  have i := linkRight h.glue (glue_ok_rot h.glue h.bundle)
  exact ⟨h.glue.regular_rightTube, h.bundle.right, i.good h.validEquation, i.standardOnCollar h.equation_on_collar⟩

end Yamabe.TorusCap.Boundary.Collar

end
end
end OAI
