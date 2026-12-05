module
public import OAI.Yamabe.Monopole.TorusCentralizers
public import OAI.Yamabe.Monopole.TorusLieCoord
public import OAI.Yamabe.Monopole.GaugeGroupAd
public import OAI.Yamabe.Monopole.GaugeBracket

namespace OAI

/-!
# Diagonal adjoint action and infinitesimal action
-/
public section
namespace Yamabe.Monopole
open Manifolds
open Complex (I)

namespace GaugeAlgebra

theorem root_ad_lift (a : Axis) (d : DiagonalTorus) (x : GaugeAlgebra) :
    root a (CoveringGaugeGroup.ad (DiagonalTorus.lift d) x) = (a.char d : ℂ) * root a x :=
  root_ad_aux d x (CoveringGaugeGroup.ad (DiagonalTorus.lift d) x)
    (fun i => by rw [CoveringGaugeGroup.pr_ad, DiagonalTorus.pr_lift]) (CoveringGaugeGroup.last_ad _ _) a

theorem root_ad_gauge (a : Axis) (d : DiagonalTorus) (x : GaugeAlgebra) :
    root a (GaugeGroup.ad (DiagonalTorus.gauge d) x) = (a.char d : ℂ) * root a x := by
  have e : GaugeGroup.ad (DiagonalTorus.gauge d) x = CoveringGaugeGroup.ad (DiagonalTorus.lift d) x := by
    change GaugeGroup.ad (GaugeGroup.proj (DiagonalTorus.lift d)) x = _
    rw [GaugeGroup.ad_proj]
  rw [e, root_ad_lift]

end GaugeAlgebra

theorem TorusAngles.fixed_iff (t : TorusAngles) (x : GaugeAlgebra) :
    GaugeGroup.ad (DiagonalTorus.gauge t.diag) x = x ↔ x ∈ CentralizerAlgebra t.roots :=
  CentralizerAlgebra.fixed_iff t (GaugeGroup.ad (DiagonalTorus.gauge _)) (fun a => GaugeAlgebra.root_ad_gauge a _ x)

theorem TorusAngles.fixed_lift_iff (t : TorusAngles) (x : GaugeAlgebra) :
    CoveringGaugeGroup.ad (DiagonalTorus.lift t.diag) x = x ↔ x ∈ CentralizerAlgebra t.roots :=
  CentralizerAlgebra.fixed_iff t (CoveringGaugeGroup.ad (DiagonalTorus.lift _)) (fun a => GaugeAlgebra.root_ad_lift a _ x)

namespace ImaginaryQuaternion

theorem bracket_z (r : ℝ) (v : ImaginaryQuaternion) :
    Lie.ad Sp1 (r • Z) v = mk 0 (2*r*v 2) (-2*r*v 1) := by
  rw [Sp1.lie_ad_coord]
  simp [Z, mul_assoc]

theorem root_bracket_z (r : ℝ) (v : ImaginaryQuaternion) (h) :
    root h (Lie.ad Sp1 (r • Z) v) =
      I * (![0,2,-2] h * r : ℝ) * root h v := by
  rw [bracket_z]
  fin_cases h
  · simp [root_zero]
  · apply Complex.ext <;> simp [root_one, Complex.div_re, Complex.div_im] <;> ring
  · apply Complex.ext <;> simp [root_two, Complex.div_re, Complex.div_im] <;> ring

end ImaginaryQuaternion
namespace GaugeAlgebra

theorem root_bracket_lift (a : Axis) (t : TorusAngles) (x : GaugeAlgebra) :
    root a (bracket (TorusAngles.lie t) x) = I * a.eval t * root a x := by
  cases a with
  | inl p =>
    rcases p with ⟨i,h⟩
    rw [root_inl, root_inl, Axis.eval_inl, pr_bracket, TorusAngles.pr_lie, ImaginaryQuaternion.root_bracket_z]
  | inr u => cases u; simp [root_inr, Axis.eval_inr, last_bracket]

theorem root_bracket (a : Axis) (t : TorusAngles) (x : GaugeAlgebra) :
    root a (Lie.ad GaugeGroup (TorusAngles.lie t) x) = I * a.eval t * root a x := by
  rw [GaugeGroup.lie_ad]
  exact root_bracket_lift ..

end GaugeAlgebra
end Yamabe.Monopole

end

end OAI
