module

public import OAI.Yamabe.Monopole.BackgroundDefs
public import OAI.Yamabe.Monopole.Operator
public import OAI.Yamabe.Monopole.AlmostKahlerAdaptedDef
public import OAI.Yamabe.Monopole.AlmostKahlerValidDef
public import OAI.Yamabe.Monopole.SpinCorrectionDef
import OAI.Yamabe.Monopole.FrameCovariance
import OAI.Yamabe.Manifolds.Bundle.Basic

namespace OAI

set_option autoImplicit false
set_option maxSynthPendingDepth 8

public section
namespace Yamabe.Monopole.Defect
open Manifolds PointwiseIdentity
open scoped NormedInstances

variable {X : Type} [TopologicalSpace X] [Space X]
  {E : Type} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [RegularModel X ⊤]
  {a : X → TwistedAlmostKahler E} {q : Equation X} {B : Bundle X SpinGaugeGroup}
  {A : Connection X AdjointGaugeGroup} {v : X → Spinor}
  {x : X} {α : Form X ℝ 1} {g : X → SpinGaugeGroup}

/-- Spinor covariant derivative in a frame realizing the twisted almost-Kähler presentation. -/
theorem nabla_frame
    (hB : B.Regular ⊤) (hq : q.RegularBackground B.rotationBundle)
    (hα : q.rotationConnection x = TwistedAlmostKahler.conn B.rotationBundle q.solderForm a x)
    (hv : B.positiveSpinors.SmoothSectionAt 1 v x)
    (hg : B.SmoothFrameAt ⊤ g x)
    (hp : TwistedAlmostKahler.Presents q.solderForm.orient q.metric a
      (fun y => TwistedAlmostKahler.inFrame (q.solderForm y) (SpinGaugeGroup.rot (g y))) α x)
    (p : E) :
    let w y := SpinGaugeGroup.pos (g y)⁻¹ (v y)
    SpinGaugeGroup.pos (g x)⁻¹ (q.nabla B A v x p) =
      diff w x p +
        (Spinor.act (B.adjointGaugeBundle.potential (SpinGaugeGroup.adj ∘ g) A x p) (w x) +
          (-(Alternating.to1 (α x) p / 2)) • Complex.I • w x) := by
  intro w
  let z := Configuration.pair A v
  rw [← fq_theta (B := B)] at hp
  have he := fq_pot hB hq hg hp hα p
  calc
    _ = (fq B g q).nabla 1 (fz B g z).A (fz B g z).v x p := by
      rw [nab_cov (z := z) hB (hg.of_le le_top) hv]
      rfl
    _ = _ := by
      rw [nab_flat, repConn_eq he, fz_conn]
      rfl

end Yamabe.Monopole.Defect

end
end OAI
