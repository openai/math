module

public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Piano
public import OAI.NumberTheory.Langlands.Probe.Pencil
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.StencilCone

/-!
# Spotlight cover and spot coordinates

Every point in the tube can be read using some positive generating pencil
provided pencils are richly available.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Test
open DG Lab

/-- Existence of covering operators. -/
class OperatorLaw : Prop where
  operator {ι : Type} {S : Test ι} {d} {z} : S.Rich d → z ∈ S.cone.tube →
    ∃ (σ : Type) (_ : Fintype σ) (g : σ → ℕ) (s : Stencil σ ι) (α : Probe.Pencil g S.T), ∃ w,
      S.Staged α s ∧ s.route w = z ∧ Probe.Pencil.At α w

theorem Rich.operator [OperatorLaw] {ι : Type} {S : Test ι} {d z}
    (r : S.Rich d) (hz : z ∈ S.cone.tube) :
    ∃ (σ : Type) (_ : Fintype σ) (g : σ → ℕ) (s : Stencil σ ι) (α : Probe.Pencil g S.T), ∃ w,
      S.Staged α s ∧ s.route w = z ∧ Probe.Pencil.At α w :=
  OperatorLaw.operator r hz

end Test

namespace Lab

theorem spot_eq {ι : Type} (z : ι → ℂ) (t : ℝ) : Probe.spot z t = -re z - t • im z := rfl

namespace Stencil

variable {σ ι : Type} [Finite σ] (s : Stencil σ ι)

/-- Stencil action on real labels. -/
def realLabel (x : σ → ℝ) : ι → ℝ :=
  qr s.origin + rx s.mat x

@[fun_prop] theorem continuous_realLabel : Continuous s.realLabel :=
  continuous_const.add s.route.continuous_vec

@[simp] theorem realLabel_qr (x) : s.realLabel (qr x) = qr (s.label x) := by
  simp [realLabel, label]

@[simp] theorem realLabel_real (x) : s.realLabel (Probe.real x) = qr (s.label x) :=
  s.realLabel_qr x

@[simp] theorem realLabel_spot (w t) :
    s.realLabel (Probe.spot w t) = Probe.spot (s.route w) t := by
  rw [spot_eq, spot_eq, realLabel, map_sub, map_neg, map_smul, Route.re_run,
    route_zero, map_neg, re_rc, route_vec, im_route]
  abel

end Stencil
end Lab
end OAI.NumberTheory.Langlands.LatticeModifications
