module

public import OAI.Yamabe.Surgery.ProductGeometry.ShearData
public import OAI.Yamabe.Manifolds.SpaceLocalDiffeomorphism

namespace OAI

/-!
# Interface: seam shears
-/

@[expose] public section
namespace Yamabe.Surgery.ProductGeometry

open Filter Topology Manifolds

variable {X : Type*} [TopologicalSpace X] [Space X] [Model X (ℝ × ℝ)]

/-- Standard area in some local coordinates around each point. -/
def Shear.Darboux (w : X → Alternating (ℝ × ℝ) ℝ 2) : Prop :=
  ∀ y : X, ∃ (f : ℝ × ℝ → X) (x : ℝ × ℝ),
    f x = y ∧ LocalDiffeomorphismAt ⊤ f x ∧
    ∀ᶠ z in 𝓝 x, ∀ u v : ℝ × ℝ,
      w (f z) ![diff f z u, diff f z v] = u.1 * v.2 - u.2 * v.1

variable (X)

/-- Formulas for symplectic seam shears on smooth Hausdorff surfaces. -/
class Shear.Geometry : Prop where
  invLA_shear {w : X → Alternating (ℝ × ℝ) ℝ 2} {a : X → UnitAddCircle}
      (hw : Shear.Darboux w) (ha : Smooth ⊤ a)
      {x : Collar X} (hx : x.1.1 = 0) :
    LocalInverseAt ⊤ (shear w a) (shear w (-a)) x
  shear_collar {w : X → Alternating (ℝ × ℝ) ℝ 2} {a : X → UnitAddCircle}
      (hw : Shear.Darboux w) (ha : Smooth ⊤ a)
      (f : Cyl → X) (d : ℤ) (c : UnitAddCircle) {x : Cyl × Cyl} (hx : x.1.1 = 0)
      (hf : LocalDiffeomorphismAt ⊤ f x.2)
      (hfw : ∀ᶠ y in 𝓝 x.2, ∀ u v : ℝ × ℝ,
        w (f y) ![diff f y u, diff f y v] = u.1 * v.2 - u.2 * v.1)
      (hfa : ∀ᶠ y in 𝓝 x.2, a (f y) = d • y.2 + c) :
    ∀ᶠ z in 𝓝 x, shear w a (z.1, f z.2) =
      ((z.1.1, z.1.2 + (d • z.2.2 + c)), f (z.2.1 - (d : ℝ) * z.1.1, z.2.2))

export Shear.Geometry (invLA_shear shear_collar)

end Yamabe.Surgery.ProductGeometry

end

end OAI
