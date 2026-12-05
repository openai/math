module
public import OAI.Yamabe.Dirac.LeviCivitaDef
public import OAI.Yamabe.Monopole.Operator
public import OAI.Yamabe.Monopole.BackgroundDefs
public import OAI.Yamabe.Monopole.SpinControl
public import OAI.Yamabe.Manifolds.LaplacianOperators
public import OAI.Yamabe.Monopole.SpinorLift
import OAI.Yamabe.Manifolds.Solder.SolderConnection
import OAI.Yamabe.Monopole.SpinFull
import OAI.Yamabe.Dirac.MatterCurvature
import OAI.Yamabe.Monopole.GaugeCurvature
import OAI.Yamabe.Monopole.ChiralActionLie
import OAI.Yamabe.Monopole.ConfigurationJoin
import OAI.Yamabe.Manifolds.Bundle.Curvature
import OAI.Yamabe.Manifolds.Riemannian.Regularity
import OAI.Yamabe.Manifolds.Alternating.Basic

namespace OAI

/-!
# Weitzenböck for equation solutions
-/

public section
noncomputable section
namespace Yamabe.Dirac
open Manifolds Set Filter Topology
open scoped RealInnerProductSpace Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

open Monopole

variable
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {X : Type} [TopologicalSpace X] [Space X] [Model X F]
  [RegularModel X ⊤]

/-- Spin curvature for the Levi-Civita background. -/
theorem curvatureTerm_spinCurv_leviCivita {P : Bundle X SO4} {θ : Solder X E4}
    (hP : P.Regular ⊤)
    (hθ : P.SmoothSolder ⊤ θ)
    (x : X) (v : Spinor) :
    curvatureTerm (V := ImaginaryQuaternion) Spinor.cliff Spinor.cliff' Spinor.spin.dLie
      (Equation.spinCurvature P θ (θ.leviCivita P) x) v =
      (θ.metric.scalar x / 4) • v := by
  have hc : P.SmoothConnection ⊤ (θ.leviCivita P) :=
    Solder.Regular.smoothConnection_leviCivita ⊤ (by simpa using hθ) SO4.full (by simpa using hP)
  refine spin_lichnerowicz hP hθ hc (fun y ↦ ?_) x v
  exact Solder.RegularWithin.leviCivitaWithin_parallel (Solder.RegularWithin.of_le (hθ y) le_top)
    SO4.full (mem_univ y) uniqueDiffOnLeaves_univ (Bundle.RegularWithin.of_le (hP y) le_top)

open ContinuousLinearMap

private lemma moment_curvatureTerm (F : Alternating E4 GaugeAlgebra 2) (v : Spinor) :
    ⟪curvatureTerm Spinor.cliff Spinor.cliff' Spinor.act F v, v⟫ =
      ⟪DualityComponents.plus F, Spinor.moment v⟫ := by
  rw [curvatureTerm_apply E4.basis, ← one_div]
  exact Spinor.inner_cliff_curvature _ _

omit [FiniteDimensional ℝ F] in
private lemma inner_curvatureTerm {B : Bundle X SpinGaugeGroup} {x : X} (q : Equation X)
    (z : Configuration X)
    (hB : B.RegularWithin 2 univ x)
    (hc : B.SmoothConnectionWithin 1 (q.conn z.A) univ x)
    (v : Spinor) :
    ⟪curvatureTerm Spinor.cliff Spinor.cliff' SpinGaugeGroup.pos.dLie
      (Alternating.pull (q.solderForm x).inverse (B.curvatureWithin (q.conn z.A) univ x)) v, v⟫ =
      ⟪q.FplusWithin B z.A univ x, Spinor.moment v⟫ +
        ⟪curvatureTerm (V := ImaginaryQuaternion) Spinor.cliff Spinor.cliff' Spinor.spin.dLie
          (Equation.spinCurvature B.rotationBundle q.solderForm q.rotationConnection x) v, v⟫ := by
  change ⟪spinorCliffordPair.curvatureTerm _ v, v⟫ = _
  rw [matter_curvatureTerm, add_apply, inner_add_left, moment_curvatureTerm, add_comm,
    ← Alternating.pull_map, ← Bundle.curvatureWithin_push _ (mem_univ x) uniqueDiffOnLeaves_univ hB hc,
    ← Alternating.pull_map _ SpinGaugeGroup.rot.dLie, ← Bundle.curvatureWithin_push _ (mem_univ x) uniqueDiffOnLeaves_univ hB hc,
    Equation.conn, push_adj_joinConn, push_rot_joinConn]
  rfl

omit [FiniteDimensional ℝ F] [RegularModel X ⊤] in
private lemma spin_twistTerm (q : Equation X) (P : Bundle X SO4) (A : Connection X AdjointGaugeGroup)
    (x : X) (b : E4 →L[ℝ] Spinor) :
    twistTerm Spinor.cliff Spinor.cliff' SpinGaugeGroup.pos.dLie
      ((q.conn A x - joinConn (q.solderForm.leviCivita P) A x) ∘L (q.solderForm x).inverse) b =
    twistTerm (V := ImaginaryQuaternion) Spinor.cliff Spinor.cliff' Spinor.spin.dLie
      (Equation.spinDifference P q.solderForm q.rotationConnection x) b := by
  have hd (e : F) :
      (q.conn A x - joinConn (q.solderForm.leviCivita P) A x) e =
        ((q.rotationConnection x - q.solderForm.leviCivita P x) e, 0) := Prod.ext rfl (sub_self (A x e))
  rw [twistTerm_apply E4.basis, twistTerm_apply E4.basis]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [comp_apply, hd, SpinGaugeGroup.dLie_pos_spin, ← Spinor.dLie_spin]
  rfl

/-- Paired Weitzenböck formula on a solution. Inner Dirac uses
background α; outer Dirac uses Levi-Civita background. The discrepancy
couples to ∇v through positive-spin projection only. -/
theorem solution_weitzenbock {q : Equation X} {B : Bundle X SpinGaugeGroup}
    {z : Configuration X} {x : X}
    (hB : B.Regular ⊤)
    (hq : q.RegularBackground B.rotationBundle)
    (hz : B.SmoothConfigAt 2 z x)
    (hsol : ∀ᶠ y in 𝓝 x, q.operator B z y = 0) :
    ⟪B.positiveSpinors.laplacian q.metric (Connection.push SpinGaugeGroup.pos (q.conn z.A)) z.v x, z.v x⟫ =
      ⟪q.prescription x (z.v x), Spinor.moment (z.v x)⟫ +
      ⟪curvatureTerm (V := ImaginaryQuaternion) Spinor.cliff Spinor.cliff' Spinor.spin.dLie
        (Equation.spinCurvature B.rotationBundle q.solderForm q.rotationConnection x) (z.v x), z.v x⟫ -
      ⟪twistTerm (V := ImaginaryQuaternion) Spinor.cliff Spinor.cliff' Spinor.spin.dLie
        (Equation.spinDifference B.rotationBundle q.solderForm q.rotationConnection x)
        (q.nabla B z.A z.v x ∘L (q.solderForm x).inverse), z.v x⟫ := by
  have ht : B.rotationBundle.SmoothSolder ⊤ q.solderForm := fun y ↦ hq.solder y (mem_univ y)
  have ht' : Solder.RegularWithin (B.push SpinGaugeGroup.rotRep) 2 q.solderForm univ x :=
    Solder.RegularWithin.of_le (ht x) le_top
  have hl := leviCivitaCompatible_of_push SO4.full SpinGaugeGroup.rot hB ht (push_rot_joinConn _ z.A)
  have hb : B.RegularWithin 2 univ x := Bundle.RegularWithin.of_le (hB x) le_top
  have hc : B.SmoothConnectionWithin 1 (q.conn z.A) univ x :=
    Bundle.SmoothConnectionWithin.joinConn (Bundle.SmoothConnectionWithin.of_le (hq.alpha x (mem_univ x)) le_top)
      (hz.1.of_le (by decide)) (mem_univ x) uniqueDiffOnLeaves_univ (hb.of_le (by decide))
  have he : EquivariantSymbol SpinGaugeGroup.rotRep SpinGaugeGroup.pos SpinGaugeGroup.neg Spinor.cliff := spinorCliffordPair.sym

  have h := weitzenbock_mixed he Spinor.cliff'_cliff (mem_univ x) uniqueDiffOnLeaves_univ hb ht' hc (hl x) hz.2

  have hd : operatorWithin Spinor.cliff q.solderForm SpinGaugeGroup.pos B (q.conn z.A) z.v univ =ᶠ[𝓝[univ] x] 0 := by
    rw [nhdsWithin_univ]
    exact hsol.mono fun y hy ↦ ((q.operatorWithin_eq_zero ..).mp hy).2
  rw [operatorWithin_congr (mem_univ x) hd, operatorWithin_zero, Pi.zero_apply,
    add_sub_assoc, eq_comm, neg_add_eq_zero, spin_twistTerm] at h

  rw [← ((q.operatorWithin_eq_zero ..).mp hsol.self_of_nhds).1, ← inner_curvatureTerm q z hb hc,
    ← inner_sub_left]
  exact congrArg (fun a ↦ ⟪a, z.v x⟫) h

end Yamabe.Dirac

end
end
end OAI
