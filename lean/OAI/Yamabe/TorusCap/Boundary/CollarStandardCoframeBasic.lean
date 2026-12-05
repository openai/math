module
public import OAI.Yamabe.TorusCap.Boundary.CollarStandardCoframe
public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.Manifolds.Tube.CollarOrientation
public import OAI.Yamabe.Manifolds.TorusOrientation
public import OAI.Yamabe.Manifolds.Solder.InducedOrientation
import OAI.Yamabe.Manifolds.Tube.Differential
import OAI.Yamabe.Manifolds.FiniteProducts
import OAI.Yamabe.Fredholm.LinearSign
import OAI.Yamabe.TorusCap.Hexagonal.Identities

namespace OAI

/-! Collar normalization from solder normalization. -/

set_option autoImplicit false

public section
noncomputable section
namespace Yamabe.TorusCap.Boundary.Collar
open Yamabe.Manifolds Yamabe.Monopole
open scoped RealInnerProductSpace

venues X E
include E

variable {t : Tube X Tor3} {S : FramedBundle X Tor3 SO4}
variable {θ : Solder X E4}

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
theorem StandardCoframe.metric (h : StandardCoframe t S θ) :
    Set.EqOn (Riemannian.pullWithin t.embedding t.domain θ.metric) (Solder.metric Hexagonal.frame) t.domain := by
  intro z hz
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  change ⟪(θ (t.embedding z) ∘L diffWithin t.embedding t.domain z) u,
          (θ (t.embedding z) ∘L diffWithin t.embedding t.domain z) v⟫ =
         ⟪Hexagonal.frame z u, Hexagonal.frame z v⟫
  rw [h z hz]
  exact (SO4.val _).inner_map_map _ _

open Fredholm
omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
theorem StandardCoframe.pos (h : StandardCoframe t S θ) (ht : t.Regular) :
    t.Oriented θ.orient threeTorusOrientation := by
  intro z hz
  have hall : LinearOrientation.Pos ((Orientation.real.prod threeTorusOrientation) z) (LinearOrientation.coordinateOrientation 4)
      (θ (t.embedding z) ∘L diffWithin t.embedding t.domain z) := by
    rw [h z hz]
    exact (LinearOrientation.pos_iff_det_pos.mpr (SO4.det_pos _)).comp (Hexagonal.geometry.frame_pos z)
  apply hall.of_comp_left
  apply LinearOrientation.pos_cmap_symm
  exact (((ht.diffEquiv hz).bijective).of_comp_iff _).mp hall.bijective

end Yamabe.TorusCap.Boundary.Collar

end
end
end OAI
