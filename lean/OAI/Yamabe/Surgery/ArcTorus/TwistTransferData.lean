module

public import OAI.Yamabe.Surgery.ArcTorus.TwistReplacementData
public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.Surgery.ToricCorner.PitchScale
public import OAI.Yamabe.Surgery.CalibrationFamilies
public import OAI.Yamabe.Surgery.CalibrationAlmostKahlerData
public import OAI.Yamabe.Surgery.CoframePair
public import OAI.Yamabe.Surgery.ProductGeometry.SurfaceProfileData

namespace OAI

/-!
# Transfer across arc surgery

 `Y` is obtained from `X` by surgery in tube `e`, with
natural bijection `j`. Given old geometry `A` as in `Band`, we'll produce
new geometry `B` and a modified bijection `i` étale off a wall `W`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace Yamabe.Surgery.ArcTorus.Twist

open Filter Set Topology Yamabe.Manifolds Yamabe.Surgery.ToricCorner

venue X (Rn 4)
venue Y (Rn 4)

/-- Plateau zone in tube. -/
def zone (w S R : ℝ) : Set Coord :=
  {z ∈ tubeDomain w | z.2.1 ∈ Icc (thin R (0.3*S)) (thin R (0.2*S))}

/-- Fermi × cusp model. -/
def base (L : ℝ) (z : Coord) : CalibrationClass (TangentFiber Coord) :=
  ((ProductGeometry.hyper L z.1.1).prod (ProductGeometry.cusp z.2.1)).forgetSign

structure Band (w S R L : ℝ) (e : Coord → X) (A : ℝ → X → CalibrationClass (TangentFiber X)) :
    Prop where
  reg (D : ℝ) (x : X) : CalibrationClass.RegularAt A D x
  vol (D : ℝ) (x : X) : (A D x).volume ≠ 0
  model (D : ℝ) : EqOn (CalibrationClass.pullField e (A D)) (base L) (zone w S R)

structure Transfer (w S R C η : ℝ) (e : Coord → X) (j : X ≃ Y)
    (A : ℝ → X → CalibrationClass (TangentFiber X)) (B : ℝ → Y → CalibrationClass (TangentFiber Y))
    (i : X ≃ Y) (W : Set X) : Prop where
  reg (D : ℝ) (y : Y) : CalibrationClass.RegularAt B D y
  vol (D : ℝ) (y : Y) : (B D y).volume ≠ 0

  wall : W = e '' {z | |z.1.1| ≤ w/8 ∧ z.2.1 = thin R (0.25*S)}
  closed : IsClosed W
  image_closed : IsClosed (i '' W)
  image_small : ∃ f : (ℝ × UnitAddCircle) × UnitAddCircle → Y, ∃ K,
    IsCompact K ∧ (∀ z ∈ K, SmoothAt ⊤ f z) ∧ i '' W = f '' K

  outside {x : X} (hx : x ∉ e '' tubeDomain w) : (i : X → Y) =ᶠ[𝓝 x] j
  la {x : X} (hx : x ∉ W) : LocalDiffeomorphismAt ⊤ i x
  axis {x : X} (hx : x ∉ W) (D : ℝ) :
    (CalibrationClass.pullField i (B D) x).axis = (A D x).axis
  metric {x : X} (hx : x ∉ W) (D : ℝ) (v : TangentFiber X) :
    (CalibrationClass.pullField i (B D) x).metric v v ≤ C * (A D x).metric v v

  patch (x : X) :
    (x ∉ W ∧ ∀ D, CalibrationClass.pullField i (B D) x = A D x) ∨
    (x ∈ e '' zone w S R ∧ (∀ D D', B D (i x) = B D' (i x)) ∧
      ∀ D, CalibrationClass.Bound 1 1 (B D (i x)) ∧ (B D (i x)).torsion.norm ≤ η)

end Yamabe.Surgery.ArcTorus.Twist

end

end OAI
