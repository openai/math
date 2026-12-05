module

public import OAI.Yamabe.Surgery.Drilling.AnnulusProfile
public import OAI.Yamabe.Localization.HybridGeometry
public import OAI.Yamabe.Monopole.AlmostKahlerValidDef
public import OAI.Yamabe.Manifolds.TorusCharts

namespace OAI

/-! # Exceptional raw half-corner
Use the direct double cover, normal momenta and two short angles.
Coordinates are ordered momentum pair (as ℂ), then angle pair; the
positive orientation upstairs will be the negative product orientation.
-/

set_option autoImplicit false

public noncomputable section
namespace Yamabe.Surgery.Drilling.CornerProfile

open Manifolds Monopole _root_.OAI.Yamabe.Localization
open scoped Yamabe.NormedInstances

local notation "CapCoord" => ℂ × UnitAddCircle × UnitAddCircle

/-- Orthonormal coframe in raw coordinates at momentum z. -/
def wedge (P : CornerProfile) (R : ℝ) : Solder CapCoord E4 := fun w =>
  LinearMap.toContinuousLinearMap (show (ℂ × ℝ × ℝ) →ₗ[ℝ] E4 from {
    toFun v := E4.mk
      (v.1.re / P.scaledLength R w.1.re)
      (P.scaledLength R w.1.re * v.2.1)
      (v.1.im / P.scaledLength R w.1.im)
      (P.scaledLength R w.1.im * v.2.2)
    map_add' u v := by
      ext i; fin_cases i <;> simp [add_div, mul_add]
    map_smul' c u := by
      ext i; fin_cases i <;> simp <;> ring
  })

theorem wedge_apply (P : CornerProfile) (R : ℝ) (w : CapCoord) (v : ℂ × ℝ × ℝ) :
    P.wedge R w v = E4.mk
      (v.1.re / P.scaledLength R w.1.re)
      (P.scaledLength R w.1.re * v.2.1)
      (v.1.im / P.scaledLength R w.1.im)
      (P.scaledLength R w.1.im * v.2.2) := by rfl

/-- Momentum potential in raw coordinates. -/
def alpha : Form CapCoord ℝ 1 := fun w =>
  Alternating.of1 (LinearMap.toContinuousLinearMap (show (ℂ × ℝ × ℝ) →ₗ[ℝ] ℝ from {
    toFun v := w.1.re * v.2.1 + w.1.im * v.2.2
    map_add' u v := by simp; ring
    map_smul' c u := by simp; ring
  }))

theorem alpha_apply (w : CapCoord) (v : Fin 1 → ℂ × ℝ × ℝ) :
    alpha w v = w.1.re * (v 0).2.1 + w.1.im * (v 0).2.2 := by rfl

venues X E

/-- A raw exceptional chart (topological conditions separately) presents
the indicated base geometry before drilling, on the indicated momentum radius.
-/
structure LocalModel (P : CornerProfile) (δ R : ℝ) (raw : CapCoord → X)
    (o : Orientation X) (b : HybridGeometry X) : Prop where
  presents (w : CapCoord) (hw : ‖w.1‖ < δ) :
    TwistedAlmostKahler.Presents (o.pull raw) (b.g.pull raw) (TwistedAlmostKahler.mpull raw b.kahlerData)
      (P.wedge R) alpha w
  weight (w : CapCoord) (hw : ‖w.1‖ < δ) : (b.kahlerData (raw w)).q = P.scaledWeight R w.1
  full (w : CapCoord) (hw : ‖w.1‖ < δ) : b.σ (raw w) = 1

end Yamabe.Surgery.Drilling.CornerProfile

end

end OAI
