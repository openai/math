module

public import OAI.Yamabe.Surgery.ProductGeometry.CollarConditions
public import OAI.Yamabe.Surgery.ProductGeometry.ShearData
public import OAI.Yamabe.Surgery.Seam.RotationData
public import OAI.Yamabe.Surgery.ToricCorner.ShearStatic
public import OAI.Yamabe.Surgery.ToricCorner.FormsFrame

namespace OAI

/-!
# Interface: thick seam recipe from shear

Intermediate input for the seam system. The shear side of a seam:
common requirements, explicit coframe on toric overlap, agreement
with shear-pullback product at zero. The rotation side will match it.
-/

@[expose] public section

noncomputable section

namespace Yamabe.Surgery.ProductGeometry.CollarSystem

open Manifolds Filter Topology

def shearFrameE (d s : ℝ) (z : Pair) : Alternating (TangentFiber Pair) ℂ 1 :=
  let m := d * deriv ToricCorner.wave (z.1.1 / s)
  let l := Real.sqrt (ToricCorner.ExceptionalProfile.U s z.1.1)
  complexPair (l • ToricCorner.dp₀) (l⁻¹ • (ToricCorner.dt₀ - m • ToricCorner.dt₁))

def shearFrameF (d s : ℝ) (z : Pair) : Alternating (TangentFiber Pair) ℂ 1 :=
  let m := d * deriv ToricCorner.wave (z.1.1 / s)
  let q := z.2.1 + d * ToricCorner.shearShift s z.1.1
  complexPair (q⁻¹ • (ToricCorner.dp₁ + m • ToricCorner.dp₀)) (q • ToricCorner.dt₁)

/-- At overlap with the toric region. `d` is minus the angular twist. -/
def ShearLaw (d s : ℝ) (w : Pair → SignedCalibration (TangentFiber Pair)) (z : Pair) : Prop :=
  (w z).weight = (pinchedCollar s z.1.1).weight ∧
  SignedCalibration.FrameIdentities w (shearFrameE d s) (shearFrameF d s) (fun y => ToricCorner.alpha (ToricCorner.momentum y)) z

structure SourceConditions (e : Seam) (w : Panels) (B : ℝ) : Prop where
  ok : CollarConditions w B
  shear_cuff (i : Fin 3) {z : Pair} :
    z.1.1 = 0 → 0 < z.2.1 → z.2.1 < Seam.rotLo →
    ∀ᶠ sx in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 z,
      ShearLaw (-(e.twist i : ℝ)) sx.1
        (SignedCalibration.pullField (Prod.map id (Pants.cuff i) : Pair → Face) (w sx.1)) sx.2
  shear_fit {z : Face} : z.1.1 = 0 → z.2 ∈ interior Pants.core →
    ∀ᶠ sx in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 z, sx.2.1.1 = 0 →
      w sx.1 =ᶠ[𝓝 sx.2] SignedCalibration.pullField (shear Pants.area e.alpha) (static sx.1)

end Yamabe.Surgery.ProductGeometry.CollarSystem

end

end

end OAI
