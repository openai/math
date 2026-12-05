module

public import OAI.Yamabe.Monopole.Operator
public import OAI.Yamabe.Monopole.EquationPullbackDef
public import OAI.Yamabe.Monopole.Pullback
public import OAI.Yamabe.Monopole.AlmostKahlerAdaptedDef
import OAI.Yamabe.Manifolds.Bundle.Projections
import OAI.Yamabe.Monopole.ChiralActionLie

namespace OAI

/-! Express equation and configuration in a frame. -/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

@[expose] public noncomputable section
namespace Yamabe.Monopole.Defect.PointwiseIdentity
open Manifolds
open scoped NormedInstances
open Complex (I)

variable {X : Type} [TopologicalSpace X] [Space X]
  {E : Type} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {q : Equation X} {z : Configuration X} {B : Bundle X SpinGaugeGroup} {g : X → SpinGaugeGroup}

abbrev fq (B : Bundle X SpinGaugeGroup) (g : X → SpinGaugeGroup) (q : Equation X) :=
  q.frame B.rotationBundle (1 : Bundle X SpinGaugeGroup).rotationBundle (SpinGaugeGroup.rot ∘ g⁻¹)

abbrev fz (B : Bundle X SpinGaugeGroup) (g : X → SpinGaugeGroup) (z : Configuration X) :=
  B.act 1 g⁻¹ z

lemma fq_theta :
    (fq B g q).solderForm = fun x => TwistedAlmostKahler.inFrame (q.solderForm x) (SpinGaugeGroup.rot (g x)) := by
  funext x
  rw [TwistedAlmostKahler.inFrame, ← map_inv]
  rfl

lemma fq_alpha :
    (fq B g q).rotationConnection = B.rotationBundle.potential (SpinGaugeGroup.rot ∘ g) q.rotationConnection := by
  change B.rotationBundle.gauge (1 : Bundle X SpinGaugeGroup).rotationBundle (SpinGaugeGroup.rot ∘ g⁻¹) q.rotationConnection = _
  rw [Bundle.rotationBundle_one, show SpinGaugeGroup.rot ∘ g⁻¹ = (SpinGaugeGroup.rot ∘ g)⁻¹ from funext fun x => map_inv _ _]
  rfl

lemma fz_conn :
    (fz B g z).A = B.adjointGaugeBundle.potential (SpinGaugeGroup.adj ∘ g) z.A := by
  change B.adjointGaugeBundle.gauge (1 : Bundle X SpinGaugeGroup).adjointGaugeBundle (SpinGaugeGroup.adj ∘ g⁻¹) z.A = _
  rw [Bundle.adjointGaugeBundle_one, show SpinGaugeGroup.adj ∘ g⁻¹ = (SpinGaugeGroup.adj ∘ g)⁻¹ from funext fun x => map_inv _ _]
  rfl

def halfSpin (r : ℝ) : ImaginaryQuaternion :=
  (-(r/2)) • ImaginaryQuaternion.Z

lemma dLie_pos_half {ξ : Lie SpinGaugeGroup} {r : ℝ} (he : ξ.1.1 = halfSpin r)
    (v : Spinor) :
    SpinGaugeGroup.pos.dLie ξ v = Spinor.act ξ.2 v + (-(r/2)) • I • v := by
  rw [SpinGaugeGroup.dLie_pos, _root_.add_apply, add_comm, he, halfSpin, map_smul, map_smul, _root_.smul_apply]
  rw [show ImaginaryQuaternion.quat ImaginaryQuaternion.Z = (I : Quaternion ℝ) by ext <;> simp [ImaginaryQuaternion.Z], Spinor.scalar_complex]

abbrev repConn (q : Equation X) (z : Configuration X) :=
  Connection.push SpinGaugeGroup.pos (q.conn z.A)

lemma repConn_eq {x : X} {p : E} {r : ℝ} (he : (q.rotationConnection x p).1 = halfSpin r)
    (v : Spinor) :
    repConn q z x p v = Spinor.act (z.A x p) v + (-(r/2)) • I • v :=
  dLie_pos_half (ξ := q.conn z.A x p) he v

lemma nab_flat (q : Equation X) (z : Configuration X) (x : X) (p : E) :
    q.nabla 1 z.A z.v x p = diff z.v x p + repConn q z x p (z.v x) := by
  rw [Equation.nabla, Equation.nablaW, Bundle.positiveSpinors_one]
  rfl

end Yamabe.Monopole.Defect.PointwiseIdentity

end

end OAI
