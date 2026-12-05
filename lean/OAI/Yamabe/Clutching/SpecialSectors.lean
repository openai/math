module

public import OAI.Yamabe.Clutching.NormalizedTransition
public import OAI.Yamabe.Clutching.HemisphereCharts
public import OAI.Yamabe.Manifolds.Solder.InducedOrientation
import OAI.Yamabe.Monopole.SpinOriented
import OAI.Yamabe.Manifolds.Solder.OrientationRegularity
import OAI.Yamabe.Manifolds.IsGram.Orientation
import OAI.Yamabe.Manifolds.Riemannian.Regularity
import OAI.Yamabe.Manifolds.ChartCalculus
import OAI.Yamabe.RoundSphere.RoundExistence
import OAI.Yamabe.RoundSphere.ChartOrientation

namespace OAI

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Yamabe.Clutching.Classification

open Manifolds RoundSphere
open Set Filter Topology

open Monopole

venue X E4
variable {w : RadialChart X} {S : Bundle X Spin4} {B B' : Bundle X SpinGaugeGroup} {n : Fin 3 → ℤ}

variable [Boundaryless X] [CompactSpace X] {o : Orientation X} {P : Bundle X SO4}

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [Boundaryless X] [CompactSpace X] in
theorem pack (hs : DiffeomorphicSphere X) {θ : Solder X E4} (hP : P.Regular ⊤)
    (hθ : P.SmoothSolder ⊤ θ) (ho : θ.orient = o) :
    ∃ r : RoundGeometry P, r.solderForm.orient = o := by
  obtain ⟨r, hr⟩ := hs.roundGeometry hP hθ
  refine ⟨r, ?_⟩
  rw [← hr, ← ho]
  funext x
  exact θ.orient_vary (hθ.isInvertible x)
    ((IsGram.std _).pull (r.smoothSolder.isInvertible x).injective)

variable (r : RoundGeometry P)

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [Boundaryless X] [CompactSpace X] in
theorem positive (ho : r.solderForm.orient = o) : (radialChart r).Positive o := by
  subst o
  have : RegularModel X 1 := reg_of_le le_top
  exact ⟨Solder.Regular.orient r.smoothSolder, r.pos_pos⟩

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [Boundaryless X] [CompactSpace X] in
theorem rot (hr : B.rotationBundle = P) : B.rotationBundle = r.spinBundle.spinRot :=
  hr.trans r.spin_rot.symm

omit [Boundaryless X] [CompactSpace X] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
theorem hasClutchDegrees_canonical (n : Fin 3 → ℤ) :
    HasClutchDegrees (radialChart r) r.spinBundle (r.canonical n) n :=
  ⟨_, rfl, HasTransition.push (gauge_presented r n) GaugeGroup.proj⟩

end Yamabe.Clutching.Classification

end

end

end OAI
