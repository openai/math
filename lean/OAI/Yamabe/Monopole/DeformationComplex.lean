module
public import OAI.Yamabe.NormedInstances.Basic
public import OAI.Yamabe.Manifolds.InfinitesimalAction
public import OAI.Yamabe.Monopole.BackgroundDefs
public import OAI.Yamabe.Monopole.Linearization
import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity
import OAI.Yamabe.Monopole.PrescriptionPullback
import OAI.Yamabe.Monopole.DualityComponents
import OAI.Yamabe.Dirac.MatterAdjoint
import OAI.Yamabe.Monopole.ChiralActionLie
import OAI.Yamabe.Dirac.SymbolAlgebra
import OAI.Yamabe.Manifolds.Bundle.FormCurvature
import OAI.Yamabe.Manifolds.Bundle.TensorConnection
import OAI.Yamabe.Manifolds.Bundle.Curvature
import OAI.Yamabe.Manifolds.SmoothGroupHom.RepresentationDerivative
import OAI.Yamabe.Manifolds.Lie.Bracket

namespace OAI

/-!
# Monopole deformation complex

Infinitesimal gauge action followed by the linearized operator is zero at solutions.
This even holds pointwise. We prove the infinitesimal covariance directly by the
Leibniz rule and curvature identity.
-/

public section

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe
open Monopole Manifolds Filter Set Topology

variable {X : Type} [TopologicalSpace X] [Space X]
  {E : Type} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [RegularModel X ⊤]
variable {s : Set X} {x : X}

variable [FiniteDimensional ℝ E]

namespace Monopole.Equation

private theorem vertical (a : GaugeAlgebra) (t : ℝ) :
    SpinGaugeGroup.rot (Lie.exp SpinGaugeGroup (t • (0, a))) = 1 := by
  rw [SpinGaugeGroup.rot.map_exp, map_smul, SpinGaugeGroup.dLie_rot]
  change Lie.exp SO4 (t • (0 : Lie SO4)) = 1
  rw [smul_zero, Lie.exp_zero]

/-- Differentiate a vertical covariance law. -/
private theorem diff_vertical {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace V] [CompleteSpace W]
    (ρ : SpinGaugeGroup →G (V ≃L[ℝ] V)) (σ : SpinGaugeGroup →G (W ≃L[ℝ] W))
    (L : (V →L[ℝ] V) →L[ℝ] W) (a : GaugeAlgebra) (w : W)
    (h : ∀ k, SpinGaugeGroup.rot k = 1 → σ k w = L (ρ k).toContinuousLinearMap) :
    σ.dLie (0, a) w = L (ρ.dLie (0, a)) := by
  apply (σ.hasDerivAt_expGL_apply _ _).unique
  exact (L.hasFDerivAt.comp_hasDerivAt _ (ρ.hasDerivAt_expGL _)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ => h _ (vertical a _))

omit [FiniteDimensional ℝ E] in
private theorem diff_selfDual (θ : E →L[ℝ] E4) (ω : Alternating E GaugeAlgebra 2) (a : GaugeAlgebra) :
    SpinGaugeGroup.selfDual.dLie (0, a) (DualityComponents.plusVia θ ω) =
      DualityComponents.plusVia θ (Alternating.map (Lie.ad AdjointGaugeGroup a) ω) := by
  rw [show Lie.ad AdjointGaugeGroup a = SpinGaugeGroup.adGauge.dLie (0, a) by
    simp [SpinGaugeGroup.adGauge, SmoothGroupHom.dLie_comp, Lie.ad]; rfl]
  apply diff_vertical SpinGaugeGroup.adGauge SpinGaugeGroup.selfDual (DualityComponents.plusVia θ ∘L Alternating.mapL.flip ω)
  intro k hk
  have h := DualityComponents.plusVia_gauge (c := θ) (SpinGaugeGroup.rot k) (SpinGaugeGroup.adGauge k) ω
  rw [show (SO4.gl (SpinGaugeGroup.rot k)).toContinuousLinearMap ∘L θ = θ by
    rw [hk, map_one]; rfl] at h
  exact h.symm

omit [FiniteDimensional ℝ E] in
private theorem diff_contract (θ : E →L[ℝ] E4) (d : E →L[ℝ] Spinor) (a : GaugeAlgebra) :
    SpinGaugeGroup.neg.dLie (0, a) (Dirac.contract Spinor.cliff θ d) =
      Dirac.contract Spinor.cliff θ (Spinor.act a ∘L d) := by
  rw [← SpinGaugeGroup.dLie_pos_gauge]
  apply diff_vertical SpinGaugeGroup.pos SpinGaugeGroup.neg (Dirac.contract Spinor.cliff θ ∘L
    (ContinuousLinearMap.compL ℝ E Spinor Spinor).flip d)
  intro k hk
  have h := Dirac.matter_adj.toEquivariantSymbol.contract_map k θ d
  rw [show (SpinGaugeGroup.rotRep k).toContinuousLinearMap ∘L θ = θ by
    change (SO4.gl (SpinGaugeGroup.rot k)).toContinuousLinearMap ∘L θ = _
    rw [hk, map_one]; rfl] at h
  exact h.symm

variable {B : Bundle X SpinGaugeGroup} {ξ : X → GaugeAlgebra} {z : Configuration X} {q : Equation X}

omit [RegularModel X ⊤] [FiniteDimensional ℝ E] in
private theorem diff_prescription
    (he : Prescription.GaugeEquivariant SpinGaugeGroup.pos SpinGaugeGroup.selfDual (q.prescription x)) {v : Spinor}
    (hd : DifferentiableAt ℝ (q.prescription x) v) (a : GaugeAlgebra) :
    SpinGaugeGroup.selfDual.dLie (0, a) (q.prescription x v) = fderiv ℝ (q.prescription x) v (Spinor.act a v) := by
  rw [← SpinGaugeGroup.dLie_pos_gauge]
  apply (SpinGaugeGroup.selfDual.hasDerivAt_expGL_apply _ _).unique
  exact (hd.hasFDerivAt.comp_hasDerivAt_of_eq _
    (SpinGaugeGroup.pos.hasDerivAt_expGL_apply _ _) (by rw [zero_smul, Lie.exp_zero, map_one]; rfl)
    ).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => (he.comb _ (vertical a _) v).symm)

section Local

variable (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hB : B.RegularWithin 2 s x)
  (hz : B.SmoothConfigWithin 1 z s x) (hξ : B.gaugeAlgebraBundle.SmoothSectionWithin 2 ξ s x)
include hx hs hB hz hξ

omit [FiniteDimensional ℝ E] in
private theorem curvature_part :
    dPlusW B q.solderForm z.A (B.actionDerivativeWithin ξ z s).A s x =
      SpinGaugeGroup.selfDual.dLie (0, ξ x) (q.FplusWithin B z.A s x) := by
  unfold FplusWithin dPlusW Solder.sd
  rw [diff_selfDual]
  apply congrArg (DualityComponents.plusVia (q.solderForm x))
  let A := Connection.ad AdjointGaugeGroup z.A
  have hP : B.adjointGaugeBundle.RegularWithin 2 s x := hB.push SpinGaugeGroup.adj
  have hQ : B.gaugeAlgebraBundle.RegularWithin 2 s x := hB.push SpinGaugeGroup.adGauge
  have hA : B.gaugeAlgebraBundle.SmoothConnectionWithin 1 A s x := hz.A.ad hx hs (hP.of_le (by decide))
  let b : Form X GaugeAlgebra 1 := fun y => Alternating.of1 (B.gaugeAlgebraBundle.covariantDerivativeWithin A ξ s y)
  have eh : (fun y => Alternating.of1 ((B.actionDerivativeWithin ξ z s).A y)) = -b := rfl
  rw [eh]
  have push := Bundle.curvatureWithin_push (Lie.Ad AdjointGaugeGroup) hx hs hP hz.A
  have hf : B.gaugeAlgebraBundle.curvatureWithin A s x = Alternating.map (Lie.ad AdjointGaugeGroup) (B.adjointGaugeBundle.curvatureWithin z.A s x) :=
    push
  rw [Bundle.covariantExteriorWithin_neg' _ _ hx hs]
  ext v : 1
  change -(B.gaugeAlgebraBundle.covariantExteriorWithin A b s x v) = Lie.ad AdjointGaugeGroup (ξ x) (B.adjointGaugeBundle.curvatureWithin z.A s x v)
  rw [Bundle.covariantExteriorWithin_covariantDerivativeWithin hx hs hQ hA hξ, hf]
  exact (Lie.ad_skew AdjointGaugeGroup _ _).symm

omit [FiniteDimensional ℝ E] in
private theorem dirac_part :
    q.diracWithin B z.A (B.actionDerivativeWithin ξ z s).v s x +
      Spinor.diracTerm (q.solderForm x) (ContinuousLinearMap.prod 0 ((B.actionDerivativeWithin ξ z s).A x)) (z.v x) =
      SpinGaugeGroup.neg.dLie (0, ξ x) (q.diracWithin B z.A z.v s x) := by
  let D := Dirac.contract Spinor.cliff (q.solderForm x)
  let β := (B.actionDerivativeWithin ξ z s).A x
  let r := (((SpinGaugeGroup.pos.dLie :
    _ →L[ℝ] Spinor →L[ℝ] Spinor) ∘L ContinuousLinearMap.prod 0 β).flip (z.v x))
  rw [show Spinor.diracTerm (q.solderForm x) (ContinuousLinearMap.prod 0 β) (z.v x) = D r from
    (Dirac.contract_apply Spinor.cliff (q.solderForm x) r).symm]
  change D (q.nablaW B z.A _ s x) + D r =
    SpinGaugeGroup.neg.dLie _ (D (q.nablaW B z.A z.v s x))
  rw [← map_add, diff_contract]
  apply congrArg D
  ext u : 1
  change q.nablaW B z.A (fun y => Spinor.act (ξ y) (z.v y)) s x u +
    SpinGaugeGroup.pos.dLie (0, β u) (z.v x) = Spinor.act (ξ x) (q.nablaW B z.A z.v s x u)
  rw [SpinGaugeGroup.dLie_pos_gauge]
  have hconn : Connection.push SpinGaugeGroup.adGauge (q.conn z.A) = Connection.ad AdjointGaugeGroup z.A := by
    rw [SpinGaugeGroup.adGauge, Connection.push_comp, Connection.ad]
    congr 1
    funext y
    rw [Connection.push_apply, SpinGaugeGroup.dLie_adj]
    rfl
  have prod : q.nablaW B z.A (fun y => Spinor.act (ξ y) (z.v y)) s x u =
      Spinor.act (B.gaugeAlgebraBundle.covariantDerivativeWithin (Connection.ad AdjointGaugeGroup z.A) ξ s x u) (z.v x)
        + Spinor.act (ξ x) (q.nablaW B z.A z.v s x u) := by
    rw [← hconn]
    have h := Bundle.covariantDerivativeWithin_equiv₂_apply B (q.conn z.A)
      SpinGaugeGroup.adGauge SpinGaugeGroup.pos SpinGaugeGroup.pos hx hs hB.self Spinor.act SpinGaugeGroup.act_pos
      (hξ.of_le (by decide)) hz.v u
    exact h
  rw [prod, add_right_comm,
    show β u = -B.gaugeAlgebraBundle.covariantDerivativeWithin (Connection.ad AdjointGaugeGroup z.A) ξ s x u from rfl, map_neg]
  rw [neg_apply, add_neg_cancel, zero_add]

omit [FiniteDimensional ℝ E] in
/-- Infinitesimal gauge covariance. At a zero of the monopole residual the
infinitesimal action lands in the kernel of the linearization. -/
theorem linearizationWithin_dactW
    (he : Prescription.GaugeEquivariant SpinGaugeGroup.pos SpinGaugeGroup.selfDual (q.prescription x))
    (hd : DifferentiableAt ℝ (q.prescription x) (z.v x)) :
    q.linearizationWithin B z (B.actionDerivativeWithin ξ z s) s x = SpinGaugeGroup.out.dLie (0, ξ x) (q.operatorWithin B z s x) := by
  unfold linearizationWithin operatorWithin
  rw [curvature_part hx hs hB hz hξ, dirac_part hx hs hB hz hξ,
      SpinGaugeGroup.out, SmoothGroupHom.dLie_prodGL, map_sub, diff_prescription he hd]
  rfl

end Local

omit [FiniteDimensional ℝ E] in
theorem linearization_dact_eq_zero (hq : q.RegularBackground B.rotationBundle) (hB : B.Regular ⊤)
    (hz : B.SmoothConfig ⊤ z) (hξ : B.gaugeAlgebraBundle.SmoothSection ⊤ ξ) (h : q.operator B z = 0) :
    q.linearization B z (B.actionDerivative ξ z) = 0 := by
  funext x
  have hd := (smooth_iff.mp (hq.prescription.fiber_smooth (mem_univ x))).differentiable (by simp)
  rw [linearization, Bundle.actionDerivative,
      linearizationWithin_dactW (mem_univ _) uniqueDiffOnLeaves_univ ((hB x).of_le le_top)
        ((hz x).of_le le_top) ((hξ x).of_le le_top) (hq.prescription.eqv _ (mem_univ _)) (hd _),
      ← operator, h, Pi.zero_apply, map_zero]

end Monopole.Equation
end Yamabe

end

end OAI
