module
public import OAI.Yamabe.NormedInstances.Basic
import OAI.Yamabe.Manifolds.Bundle.VectorSections
public import OAI.Yamabe.Monopole.EquationPullbackDef
public import OAI.Yamabe.Manifolds.InfinitesimalAction
public import OAI.Yamabe.Monopole.Linearization
import OAI.Yamabe.Monopole.PrescriptionPullback
import OAI.Yamabe.Manifolds.FormSlice
import OAI.Yamabe.Manifolds.Bundle.ConnectionSlice
import OAI.Yamabe.Manifolds.Bundle.IsolatedPoints
import OAI.Yamabe.Manifolds.Riemannian.Slice

namespace OAI

/-!
# Slicing along parameters

All differential operators for the equations with leafwise parameters can be
evaluated slice-by-slice, on raw fields (even without regularity hypotheses).
Regularity descends to slices.
-/

public section

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe
open Monopole Manifolds Filter Set Topology

variable {X : Type} [TopologicalSpace X] [Space X]
  {E : Type} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {T : Type} [TopologicalSpace T]

variable {n : ℕ∞}

variable (q : Equation (Param T × X)) (P Q : Bundle (Param T × X) SO4)
  (B C : Bundle (Param T × X) SpinGaugeGroup)
  (a : Param T × X → SO4) (k : Param T × X → SpinGaugeGroup)
  (ξ : Param T × X → GaugeAlgebra)
  (A : Connection (Param T × X) AdjointGaugeGroup) (v : Param T × X → Spinor)
  (z dz : Configuration (Param T × X)) (s : Set (Param T × X)) (p : Param T) (x : X)

namespace Manifolds.Bundle

theorem actWithin_slice :
    B.actWithin C k z s (p,x) =
      (B.pull (Prod.mk p)).actWithin (C.pull (Prod.mk p)) (k ∘ Prod.mk p)
        (z ∘ Prod.mk p) (Prod.mk p ⁻¹' s) x :=
  Prod.ext (gaugeWithin_slice B.adjointGaugeBundle C.adjointGaugeBundle (SpinGaugeGroup.adj ∘ k) z.A s p x) rfl

theorem act_slice :
    B.act C k z (p,x) =
      (B.pull (Prod.mk p)).act (C.pull (Prod.mk p)) (k ∘ Prod.mk p) (z ∘ Prod.mk p) x :=
  actWithin_slice _ _ _ _ univ _ _

theorem dactW_slice :
    B.actionDerivativeWithin ξ z s (p,x) =
      (B.pull (Prod.mk p)).actionDerivativeWithin (ξ ∘ Prod.mk p) (z ∘ Prod.mk p) (Prod.mk p ⁻¹' s) x :=
  Prod.ext (congrArg Neg.neg (covariantDerivativeWithin_slice B.gaugeAlgebraBundle (Connection.ad AdjointGaugeGroup z.A) ξ s p x)) rfl

theorem dact_slice :
    B.actionDerivative ξ z (p,x) =
      (B.pull (Prod.mk p)).actionDerivative (ξ ∘ Prod.mk p) (z ∘ Prod.mk p) x :=
  dactW_slice _ _ _ univ _ _

variable {B z s p x}

theorem SmoothConfigWithin.slice (hz : B.SmoothConfigWithin n z s (p,x)) :
    (B.pull (Prod.mk p)).SmoothConfigWithin n (z ∘ Prod.mk p) (Prod.mk p ⁻¹' s) x :=
  ⟨hz.A.slice, hz.v.pull (smoothWithin_const.prodMk smoothWithin_id) (fun _ h => h)⟩

theorem SmoothConfigAt.slice (hz : B.SmoothConfigAt n z (p,x)) :
    (B.pull (Prod.mk p)).SmoothConfigAt n (z ∘ Prod.mk p) x :=
  SmoothConfigWithin.slice (s := univ) hz

theorem SmoothConfigOn.slice (hz : B.SmoothConfigOn n z s) (p : Param T) :
    (B.pull (Prod.mk p)).SmoothConfigOn n (z ∘ Prod.mk p) (Prod.mk p ⁻¹' s) :=
  fun _ hx => (hz _ hx).slice

theorem SmoothConfig.slice (hz : B.SmoothConfig n z) (p : Param T) :
    (B.pull (Prod.mk p)).SmoothConfig n (z ∘ Prod.mk p) :=
  fun _ => (hz _).slice

theorem SmoothConfigWithin.of_slice (hp : {p} ∈ 𝓝 p)
    (hz : (B.pull (Prod.mk p)).SmoothConfigWithin n (z ∘ Prod.mk p) (Prod.mk p ⁻¹' s) x) :
    B.SmoothConfigWithin n z s (p,x) := by
  have hi : IsOpen ({p} : Set (Param T)) := isOpen_iff_mem_nhds.mpr <| by
    simpa using hp
  exact ⟨(smoothConnectionWithin_iff_slice hi).mpr hz.A, (smoothSectionWithin_iff_slice hi).mpr hz.v⟩

theorem SmoothConfigAt.of_slice (hp : {p} ∈ 𝓝 p)
    (hz : (B.pull (Prod.mk p)).SmoothConfigAt n (z ∘ Prod.mk p) x) :
    B.SmoothConfigAt n z (p,x) :=
  SmoothConfigWithin.of_slice (s := univ) hp hz

end Manifolds.Bundle

namespace Monopole.Equation

theorem frameW_slice :
    (q.frameW P Q a s).slice p =
      (q.slice p).frameW (P.pull (Prod.mk p)) (Q.pull (Prod.mk p))
        (a ∘ Prod.mk p) (Prod.mk p ⁻¹' s) :=
  Equation.ext rfl (funext (P.gaugeWithin_slice Q a q.rotationConnection s p)) rfl

theorem frame_slice :
    (q.frame P Q a).slice p =
      (q.slice p).frame (P.pull (Prod.mk p)) (Q.pull (Prod.mk p)) (a ∘ Prod.mk p) :=
  frameW_slice _ _ _ _ univ _

theorem nablaW_slice :
    q.nablaW B A v s (p,x) =
      (q.slice p).nablaW (B.pull (Prod.mk p)) (A ∘ Prod.mk p)
        (v ∘ Prod.mk p) (Prod.mk p ⁻¹' s) x :=
  B.positiveSpinors.covariantDerivativeWithin_slice (Connection.push SpinGaugeGroup.pos (q.conn A)) _ _ _ _

theorem diracWithin_slice :
    q.diracWithin B A v s (p,x) =
      (q.slice p).diracWithin (B.pull (Prod.mk p)) (A ∘ Prod.mk p)
        (v ∘ Prod.mk p) (Prod.mk p ⁻¹' s) x :=
  congrArg (Dirac.contract Spinor.cliff (q.solderForm (p,x))) (nablaW_slice q B A v s p x)

theorem FplusWithin_slice :
    q.FplusWithin B A s (p,x) =
      (q.slice p).FplusWithin (B.pull (Prod.mk p)) (A ∘ Prod.mk p) (Prod.mk p ⁻¹' s) x :=
  congrArg (DualityComponents.plusVia (q.solderForm (p,x))) (B.adjointGaugeBundle.curvatureWithin_slice A s p x)

theorem FminusWithin_slice :
    q.FminusWithin B A s (p,x) =
      (q.slice p).FminusWithin (B.pull (Prod.mk p)) (A ∘ Prod.mk p) (Prod.mk p ⁻¹' s) x :=
  congrArg (DualityComponents.minusVia (q.solderForm (p,x))) (B.adjointGaugeBundle.curvatureWithin_slice A s p x)

theorem operatorWithin_slice :
    q.operatorWithin B z s (p,x) =
      (q.slice p).operatorWithin (B.pull (Prod.mk p)) (z ∘ Prod.mk p) (Prod.mk p ⁻¹' s) x :=
  Prod.ext (congrArg (· - _) (FplusWithin_slice q B z.A s p x)) (diracWithin_slice q B z.A z.v s p x)

theorem operator_slice :
    q.operator B z (p,x) =
      (q.slice p).operator (B.pull (Prod.mk p)) (z ∘ Prod.mk p) x :=
  operatorWithin_slice _ _ _ univ _ _

theorem linearizationWithin_slice :
    q.linearizationWithin B z dz s (p,x) =
      (q.slice p).linearizationWithin (B.pull (Prod.mk p)) (z ∘ Prod.mk p) (dz ∘ Prod.mk p)
        (Prod.mk p ⁻¹' s) x := by
  unfold linearizationWithin dPlusW Solder.sd
  unfold Bundle.covariantExteriorWithin
  rw [diracWithin_slice, exteriorDerivativeWithin_param]
  rfl

theorem linearization_slice :
    q.linearization B z dz (p,x) =
      (q.slice p).linearization (B.pull (Prod.mk p)) (z ∘ Prod.mk p) (dz ∘ Prod.mk p) x :=
  linearizationWithin_slice _ _ _ _ univ _ _

variable {q P s}

theorem RegularBackgroundOn.slice (hq : q.RegularBackgroundOn P s) (p : Param T) :
    (q.slice p).RegularBackgroundOn (P.pull (Prod.mk p)) (Prod.mk p ⁻¹' s) where
  solder _ hx := (hq.solder _ hx).slice
  alpha _ hx := (hq.alpha _ hx).slice
  prescription := hq.prescription.comp (smoothOn_const.prodMk smoothOn_id) (fun _ h => h)

theorem RegularBackground.slice (hq : q.RegularBackground P) (p : Param T) :
    (q.slice p).RegularBackground (P.pull (Prod.mk p)) :=
  RegularBackgroundOn.slice hq p

end Monopole.Equation
end Yamabe

end

end OAI
