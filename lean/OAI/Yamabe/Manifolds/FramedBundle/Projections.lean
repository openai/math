module

public import OAI.Yamabe.Monopole.ConfigurationBundles
public import OAI.Yamabe.Manifolds.FramedBundle.Sections

namespace OAI

set_option autoImplicit false
@[expose] public section

noncomputable section
namespace Yamabe.Manifolds
open Yamabe.Manifolds Yamabe.Monopole

variable {L R X Y : Type}

namespace FramedBundle

variable (B : FramedBundle X Y SpinGaugeGroup)

/-- Framed rotation bundle. -/
def rotationBundle : FramedBundle X Y SO4 := B.push SpinGaugeGroup.rot

/-- Framed gauge algebra bundle. -/
def gaugeAlgebraBundle : FramedVectorBundle X Y GaugeAlgebra := B.push SpinGaugeGroup.adGauge

@[simp] theorem bundle_rotationBundle : B.rotationBundle.bundle = B.bundle.rotationBundle := rfl
@[simp] theorem frame_rotationBundle (p : ℝ × Y) : B.rotationBundle.frame p = SpinGaugeGroup.rot (B.frame p) := rfl
@[simp] theorem bundle_gaugeAlgebraBundle : B.gaugeAlgebraBundle.bundle = B.bundle.gaugeAlgebraBundle := rfl

end FramedBundle

namespace BundleGluing

variable (b : BundleGluing L R X Y SpinGaugeGroup)

def rotationBundle : BundleGluing L R X Y SO4 := b.push SpinGaugeGroup.rot
def gaugeAlgebraBundle : VectorBundleGluing L R X Y GaugeAlgebra := b.push SpinGaugeGroup.adGauge

@[simp] theorem left_rotationBundle : b.rotationBundle.left = b.left.rotationBundle := rfl
@[simp] theorem right_rotationBundle : b.rotationBundle.right = b.right.rotationBundle := rfl
@[simp] theorem whole_rotationBundle : b.rotationBundle.whole = b.whole.rotationBundle := rfl
@[simp] theorem left_gaugeAlgebraBundle : b.gaugeAlgebraBundle.left = b.left.gaugeAlgebraBundle := rfl
@[simp] theorem right_gaugeAlgebraBundle : b.gaugeAlgebraBundle.right = b.right.gaugeAlgebraBundle := rfl
@[simp] theorem whole_gaugeAlgebraBundle : b.gaugeAlgebraBundle.whole = b.whole.gaugeAlgebraBundle := rfl

end BundleGluing

end Yamabe.Manifolds

end

end

end OAI
