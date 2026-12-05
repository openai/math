module
public import OAI.Yamabe.Gauge.SmoothingCriterion
public import OAI.Yamabe.TorusCap.Boundary.CollarGaugeTrace
public import OAI.Yamabe.TorusCap.Boundary.CollarStandardEquation
public import OAI.Yamabe.Gauge.SmoothRows
public import OAI.Yamabe.TorusCap.Boundary.CollarEquations
import OAI.Yamabe.Boundary.DirichletLaplacian

namespace OAI

public section
set_option autoImplicit false
set_option maxSynthPendingDepth 8
open scoped Yamabe.NormedInstances
namespace Yamabe.Gauge

open Regularity
open Manifolds Sobolev Monopole TorusCap TorusCap.Boundary.Collar Boundary

venues X E
variable [CompactSpace X] [DimensionLEFour E]
  {t : Tube X Tor3} {B : FramedBundle X Tor3 SpinGaugeGroup} {q : Equation X}

omit [MeasurableSpace X] [BorelSpace X] in
private theorem exp_dirichlet (h : CollarCompatible t B q)
    (k : ℕ) [HighOrder k] [Fact (B.bundle.Regular ⊤)]
    (ξ : Lie (SobolevGaugeGroup B.bundle k)) (hξ : lieTrace t B k ξ = 0) :
    ∀ p ∈ t.seam, (Lie.exp (SobolevGaugeGroup B.bundle k) ξ) p = 1 := by
  rintro _ ⟨y, rfl⟩
  have hd : ξ (t.centralSlice y) = 0 := by
    apply (B.gaugeAlgebraBundle.frame (0,y)).symm.injective
    change liePointwiseTrace t B ξ y = liePointwiseTrace t B (0 : B.bundle.gaugeAlgebraBundle.SobolevSections k) y
    rw [← lieTrace_eval h.tube h.bundle, ← lieTrace_eval h.tube h.bundle, hξ, map_zero]
  rw [SobolevGaugeGroup.exp_val, hd]
  exact Lie.exp_zero SpinGaugeGroup

omit [MeasurableSpace X] [BorelSpace X] in
/-- Interior smoothing on one piece. The Dirichlet isomorphism is used only at
the smooth reference connection. -/
theorem smoothable_of_dirichlet (h : CollarCompatible t B q)
    (m : ℕ) [HighOrder m]
    (hb : ∀ A : Connection X AdjointGaugeGroup, B.bundle.adjointGaugeBundle.SmoothConnection ⊤ A →
      Function.Bijective
        ((Row B.bundle q.solderForm A m ∘L sobolevOrbitDerivative B.bundle A (m+1)).prod (lieTrace t B (m+2)))) :
    Smoothable B.bundle q t.seam m := by
  intro _ _ x hx
  have hA := ref_smooth B.bundle
  refine (orbit_hit_dirichlet (configurationAction B.bundle (m+1)) _ (dense_rows B.bundle m) x _ _ _
    (hb _ hA)
    (compact_velocity_sub_sobolevOrbitDerivative hA x)
    (fun g => ∀ p ∈ t.seam, g p = 1) (exp_dirichlet h (m+2))).mono ?_
  intro g hg
  exact ⟨hg.1, exact_boot h.validEquation hA (zero_act h.validEquation hx g) hg.2⟩

end Yamabe.Gauge

end
end OAI

namespace OAI

public section
set_option autoImplicit false
set_option maxSynthPendingDepth 8
open scoped Yamabe.NormedInstances
namespace Yamabe.Gauge

open Regularity
open Manifolds Sobolev Monopole TorusCap TorusCap.Boundary.Collar

venues L EL
venues R ER
venues X E
variable [CompactSpace L] [CompactSpace R] [CompactSpace X] [Boundaryless X]
  [DimensionLEFour EL] [DimensionLEFour ER] [DimensionLEFour E]
  [ConnectedSpace L] [ConnectedSpace R]
  {g : Glue L R X Tor3} {b : BundleGluing L R X Tor3 SpinGaugeGroup} {q : Equation X}

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace L] [BorelSpace L] [MeasurableSpace R]
    [BorelSpace R] in
/-- Both pieces admit interior smoothing by gauges identity on the seam. -/
theorem smoothable_pair (h : GluingCompatible g b q) (m : ℕ) [HighOrder m] :
    Smoothable b.left.bundle (leftEq g b.rotationBundle q) g.leftTube.seam m ∧
    Smoothable b.right.bundle (rightEq g b.rotationBundle q) g.rightTube.seam m := by
  constructor
  · exact smoothable_of_dirichlet h.left m fun _ hA =>
      Boundary.Dirichlet.row_orb_bijective_left m h hA
  · exact smoothable_of_dirichlet h.right m fun _ hA =>
      Boundary.Dirichlet.row_orb_bijective_right m h hA

end Yamabe.Gauge

end
end OAI
