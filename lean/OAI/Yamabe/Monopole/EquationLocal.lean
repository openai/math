module

public import OAI.Yamabe.Monopole.Linearization
public import OAI.Yamabe.Manifolds.Bundle.Basic
import OAI.Yamabe.Manifolds.Bundle.Projections
import OAI.Yamabe.Manifolds.Bundle.CovariantDerivative
import OAI.Yamabe.Manifolds.Bundle.Curvature
import OAI.Yamabe.Manifolds.Bundle.LocalAgreement
import OAI.Yamabe.Manifolds.Bundle.AlternatingBundle
import OAI.Yamabe.Manifolds.Bundle.CovariantExterior
import OAI.Yamabe.Manifolds.Riemannian.Regularity
import OAI.Yamabe.Manifolds.Solder.SolderConnection

namespace OAI

/-!
# Locality

We propagate the locality lemmas for the basic differential operators
(covariant derivative, curvature, exterior covariant derivative, and
Levi-Civita) through the expressions in the monopole operators. All other
operations are pointwise.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

public section

namespace Yamabe.Monopole

open Yamabe.Manifolds Set Filter
open scoped Yamabe.NormedInstances Topology

variable {X : Type} [TopologicalSpace X] [Space X]
  {E : Type} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [RegularModel X ⊤]
variable {q q' : Equation X} {θ θ' : Solder X E4} {B C : Bundle X SpinGaugeGroup}
  {A A' : Connection X AdjointGaugeGroup} {v v' : X → Spinor} {z z' dz dz' : Configuration X}
  {a a' : X → TangentFiber X →L[ℝ] GaugeAlgebra} {s t : Set X} {x : X}

omit [RegularModel X ⊤] in
private theorem diracWithin_apply :
    q.diracWithin B A v s x = Dirac.contract Spinor.cliff (q.solderForm x) (q.nablaW B A v s x) :=
  rfl

/-! ## Congruence -/

theorem Equation.nablaW_congr (hx : x ∈ s) (hst : s =ᶠ[𝓝 x] t)
    (hα : q.rotationConnection x = q'.rotationConnection x)
    (hA : A x = A' x)
    (hv : v =ᶠ[𝓝[s] x] v') :
    q.nablaW B A v s x = q'.nablaW B A' v' t x := by
  unfold Equation.nablaW
  rw [← Bundle.covariantDerivativeWithin_congr_set hst]
  refine Bundle.covariantDerivativeWithin_congr hx ?_ hv
  unfold Connection.push Equation.conn joinConn
  rw [hα, hA]

theorem Equation.diracWithin_congr (hx : x ∈ s) (hst : s =ᶠ[𝓝 x] t)
    (hθ : q.solderForm x = q'.solderForm x)
    (hα : q.rotationConnection x = q'.rotationConnection x)
    (hA : A x = A' x)
    (hv : v =ᶠ[𝓝[s] x] v') :
    q.diracWithin B A v s x = q'.diracWithin B A' v' t x := by
  rw [diracWithin_apply, diracWithin_apply, hθ, Equation.nablaW_congr hx hst hα hA hv]

theorem Equation.FplusWithin_congr (hx : x ∈ s) (hst : s =ᶠ[𝓝 x] t)
    (hθ : q.solderForm x = q'.solderForm x)
    (hA : A =ᶠ[𝓝[s] x] A') :
    q.FplusWithin B A s x = q'.FplusWithin B A' t x := by
  unfold Equation.FplusWithin Solder.sd
  rw [hθ, Bundle.curvatureWithin_congr hx hA, Bundle.curvatureWithin_congr_set hst]

theorem Equation.FminusWithin_congr (hx : x ∈ s) (hst : s =ᶠ[𝓝 x] t)
    (hθ : q.solderForm x = q'.solderForm x)
    (hA : A =ᶠ[𝓝[s] x] A') :
    q.FminusWithin B A s x = q'.FminusWithin B A' t x := by
  unfold Equation.FminusWithin Solder.asd
  rw [hθ, Bundle.curvatureWithin_congr hx hA, Bundle.curvatureWithin_congr_set hst]

theorem Equation.operatorWithin_congr (hx : x ∈ s) (hst : s =ᶠ[𝓝 x] t)
    (hθ : q.solderForm x = q'.solderForm x)
    (hα : q.rotationConnection x = q'.rotationConnection x)
    (hrx : q.prescription x = q'.prescription x)
    (hz : z =ᶠ[𝓝[s] x] z') :
    q.operatorWithin B z s x = q'.operatorWithin B z' t x := by
  have hA : z.A =ᶠ[𝓝[s] x] z'.A := hz.mono fun _ => congrArg Prod.fst
  have hv : z.v =ᶠ[𝓝[s] x] z'.v := hz.mono fun _ => congrArg Prod.snd
  unfold Equation.operatorWithin
  rw [Equation.FplusWithin_congr hx hst hθ hA, hrx, hv.eq_of_nhdsWithin hx,
    Equation.diracWithin_congr hx hst hθ hα (hA.eq_of_nhdsWithin hx) hv]

theorem dPlusW_congr (hx : x ∈ s) (hst : s =ᶠ[𝓝 x] t)
    (hθ : θ x = θ' x)
    (hA : A x = A' x)
    (ha : a =ᶠ[𝓝[s] x] a') :
    dPlusW B θ A a s x = dPlusW B θ' A' a' t x := by
  unfold dPlusW Solder.sd
  rw [hθ, ← Bundle.covariantExteriorWithin_congr_set _ _ hst]
  refine congrArg (DualityComponents.plusVia (θ' x)) (Bundle.AgreesWithin.rfl.covariantExteriorWithin_congr ?_ ?_)
  · unfold Connection.ad Connection.push
    rw [hA]
  · rw [insert_eq_of_mem hx]
    exact ha.mono fun _ => congrArg Alternating.of1

theorem Equation.linearizationWithin_congr (hx : x ∈ s) (hst : s =ᶠ[𝓝 x] t)
    (hθ : q.solderForm x = q'.solderForm x)
    (hα : q.rotationConnection x = q'.rotationConnection x)
    (hrx : q.prescription x = q'.prescription x)
    (hz : z x = z' x)
    (hdz : dz =ᶠ[𝓝[s] x] dz') :
    q.linearizationWithin B z dz s x = q'.linearizationWithin B z' dz' t x := by
  have hA : z.A x = z'.A x := congrArg Prod.fst hz
  have hv : z.v x = z'.v x := congrArg Prod.snd hz
  have hdA : dz.A =ᶠ[𝓝[s] x] dz'.A := hdz.mono fun _ => congrArg Prod.fst
  have hdv : dz.v =ᶠ[𝓝[s] x] dz'.v := hdz.mono fun _ => congrArg Prod.snd
  unfold Equation.linearizationWithin
  rw [dPlusW_congr hx hst hθ hA hdA, hrx, hv, hdv.eq_of_nhdsWithin hx,
    Equation.diracWithin_congr hx hst hθ hα hA hdv, hθ, hdA.eq_of_nhdsWithin hx]

theorem Equation.nablaW_eq_nabla (hs : s ∈ 𝓝 x) :
    q.nablaW B A v s x = q.nabla B A v x :=
  Equation.nablaW_congr (mem_of_mem_nhds hs) (eventuallyEqSet_univ.mpr hs)
    rfl rfl EventuallyEq.rfl

theorem Equation.diracWithin_eq_dirac (hs : s ∈ 𝓝 x) :
    q.diracWithin B A v s x = q.dirac B A v x :=
  Equation.diracWithin_congr (mem_of_mem_nhds hs) (eventuallyEqSet_univ.mpr hs)
    rfl rfl rfl EventuallyEq.rfl

theorem Equation.FplusWithin_eq_Fplus (hs : s ∈ 𝓝 x) :
    q.FplusWithin B A s x = q.Fplus B A x :=
  Equation.FplusWithin_congr (mem_of_mem_nhds hs) (eventuallyEqSet_univ.mpr hs)
    rfl EventuallyEq.rfl

theorem Equation.FminusWithin_eq_Fminus (hs : s ∈ 𝓝 x) :
    q.FminusWithin B A s x = q.Fminus B A x :=
  Equation.FminusWithin_congr (mem_of_mem_nhds hs) (eventuallyEqSet_univ.mpr hs)
    rfl EventuallyEq.rfl

theorem Equation.operatorWithin_eq_operator (hs : s ∈ 𝓝 x) :
    q.operatorWithin B z s x = q.operator B z x :=
  Equation.operatorWithin_congr (mem_of_mem_nhds hs) (eventuallyEqSet_univ.mpr hs)
    rfl rfl rfl EventuallyEq.rfl

theorem dPlusW_eq_dPlus (hs : s ∈ 𝓝 x) :
    dPlusW B θ A a s x = dPlus B θ A a x :=
  dPlusW_congr (mem_of_mem_nhds hs) (eventuallyEqSet_univ.mpr hs)
    rfl rfl EventuallyEq.rfl

theorem Equation.linearizationWithin_eq_linearization (hs : s ∈ 𝓝 x) :
    q.linearizationWithin B z dz s x = q.linearization B z dz x :=
  Equation.linearizationWithin_congr (mem_of_mem_nhds hs) (eventuallyEqSet_univ.mpr hs)
    rfl rfl rfl rfl EventuallyEq.rfl

/-! ## Bundle germ -/

theorem _root_.OAI.Yamabe.Manifolds.Bundle.AgreesWithin.nablaW (h : B.AgreesWithin C s x)
    (_hx : x ∈ s) :
    q.nablaW B A v s x = q.nablaW C A v s x := by
  exact (h.push SpinGaugeGroup.pos).covariantDerivativeWithin

theorem _root_.OAI.Yamabe.Manifolds.Bundle.AgreesWithin.diracW (h : B.AgreesWithin C s x)
    (hx : x ∈ s) :
    q.diracWithin B A v s x = q.diracWithin C A v s x := by
  rw [diracWithin_apply, diracWithin_apply, h.nablaW hx]

theorem _root_.OAI.Yamabe.Manifolds.Bundle.AgreesWithin.FplusW (h : B.AgreesWithin C s x)
    (_hx : x ∈ s) :
    q.FplusWithin B A s x = q.FplusWithin C A s x := by
  exact congrArg (DualityComponents.plusVia (q.solderForm x)) (h.push SpinGaugeGroup.adj).curvatureWithin

theorem _root_.OAI.Yamabe.Manifolds.Bundle.AgreesWithin.FminusW (h : B.AgreesWithin C s x)
    (_hx : x ∈ s) :
    q.FminusWithin B A s x = q.FminusWithin C A s x := by
  exact congrArg (DualityComponents.minusVia (q.solderForm x)) (h.push SpinGaugeGroup.adj).curvatureWithin

theorem _root_.OAI.Yamabe.Manifolds.Bundle.AgreesWithin.opW (h : B.AgreesWithin C s x) (hx : x ∈ s) :
    q.operatorWithin B z s x = q.operatorWithin C z s x := by
  unfold Equation.operatorWithin
  rw [h.FplusW hx, h.diracW hx]

theorem _root_.OAI.Yamabe.Manifolds.Bundle.AgreesWithin.dPlusW (h : B.AgreesWithin C s x)
    (_hx : x ∈ s) :
    dPlusW B θ A a s x = dPlusW C θ A a s x := by
  exact congrArg (DualityComponents.plusVia (θ x)) (h.push SpinGaugeGroup.adGauge).covariantExteriorWithin

theorem _root_.OAI.Yamabe.Manifolds.Bundle.AgreesWithin.linW (h : B.AgreesWithin C s x) (hx : x ∈ s) :
    q.linearizationWithin B z dz s x = q.linearizationWithin C z dz s x := by
  unfold Equation.linearizationWithin
  rw [h.dPlusW hx, h.diracW hx]

/-! ## Restriction -/

variable [FiniteDimensional ℝ E]

section

omit [FiniteDimensional ℝ E]

theorem Equation.nablaW_mono (hx : x ∈ s) (hst : s ⊆ t) (hs : UniqueDiffOnLeaves s)
    (ht : UniqueDiffOnLeaves t)
    (_hB : B.RegularWithin ⊤ t x)
    (hv : B.positiveSpinors.SmoothSectionWithin 1 v t x) :
    q.nablaW B A v s x = q.nablaW B A v t x := by
  unfold Equation.nablaW
  exact Bundle.covariantDerivativeWithin_mono_of_mem_nhdsWithin hv hx hs ht (mem_of_superset self_mem_nhdsWithin hst)

theorem Equation.diracWithin_mono (hx : x ∈ s) (hst : s ⊆ t) (hs : UniqueDiffOnLeaves s)
    (ht : UniqueDiffOnLeaves t)
    (hB : B.RegularWithin ⊤ t x)
    (hv : B.positiveSpinors.SmoothSectionWithin 1 v t x) :
    q.diracWithin B A v s x = q.diracWithin B A v t x := by
  rw [diracWithin_apply, diracWithin_apply, Equation.nablaW_mono hx hst hs ht hB hv]

theorem Equation.FplusWithin_mono (hx : x ∈ s) (hst : s ⊆ t) (hs : UniqueDiffOnLeaves s)
    (ht : UniqueDiffOnLeaves t)
    (hB : B.RegularWithin ⊤ t x)
    (hA : B.adjointGaugeBundle.SmoothConnectionWithin 1 A t x) :
    q.FplusWithin B A s x = q.FplusWithin B A t x := by
  unfold Equation.FplusWithin Solder.sd
  rw [Bundle.curvatureWithin_mono_of_mem_nhdsWithin hx hs ht (mem_of_superset self_mem_nhdsWithin hst)
    (hB.adjointGaugeBundle.of_le le_top) hA]

theorem Equation.FminusWithin_mono (hx : x ∈ s) (hst : s ⊆ t) (hs : UniqueDiffOnLeaves s)
    (ht : UniqueDiffOnLeaves t)
    (hB : B.RegularWithin ⊤ t x)
    (hA : B.adjointGaugeBundle.SmoothConnectionWithin 1 A t x) :
    q.FminusWithin B A s x = q.FminusWithin B A t x := by
  unfold Equation.FminusWithin Solder.asd
  rw [Bundle.curvatureWithin_mono_of_mem_nhdsWithin hx hs ht (mem_of_superset self_mem_nhdsWithin hst)
    (hB.adjointGaugeBundle.of_le le_top) hA]

theorem Equation.operatorWithin_mono (hx : x ∈ s) (hst : s ⊆ t) (hs : UniqueDiffOnLeaves s)
    (ht : UniqueDiffOnLeaves t)
    (hB : B.RegularWithin ⊤ t x)
    (hz : B.SmoothConfigWithin 1 z t x) :
    q.operatorWithin B z s x = q.operatorWithin B z t x := by
  unfold Equation.operatorWithin
  rw [Equation.FplusWithin_mono hx hst hs ht hB hz.A,
    Equation.diracWithin_mono hx hst hs ht hB hz.v]

theorem dPlusW_mono (hx : x ∈ s) (hst : s ⊆ t) (hs : UniqueDiffOnLeaves s)
    (_ht : UniqueDiffOnLeaves t)
    (_hB : B.RegularWithin ⊤ t x)
    (ha : ((tangentBundle X).hom B.gaugeAlgebraBundle).SmoothSectionWithin 1 a t x) :
    dPlusW B θ A a s x = dPlusW B θ A a t x := by
  exact congrArg (DualityComponents.plusVia (θ x)) (Bundle.covariantExteriorWithin_subset _ _ hx hs hst ha.alternatingTensors_of1)

theorem Equation.linearizationWithin_mono (hx : x ∈ s) (hst : s ⊆ t) (hs : UniqueDiffOnLeaves s)
    (ht : UniqueDiffOnLeaves t)
    (hB : B.RegularWithin ⊤ t x)
    (hdz : B.configDifferences.SmoothSectionWithin 1 dz t x) :
    q.linearizationWithin B z dz s x = q.linearizationWithin B z dz t x := by
  have hA : ((tangentBundle X).hom B.gaugeAlgebraBundle).SmoothSectionWithin 1 dz.A t x := SmoothWithin.fst hdz
  have hv : B.positiveSpinors.SmoothSectionWithin 1 dz.v t x := SmoothWithin.snd hdz
  unfold Equation.linearizationWithin
  rw [dPlusW_mono hx hst hs ht hB hA,
    Equation.diracWithin_mono hx hst hs ht hB hv]

end

/-! ## Principal operator -/

private noncomputable def bg (B : Bundle X SpinGaugeGroup) (θ : Solder X E4) (s : Set X) :
    Equation X :=
  ⟨θ, θ.leviCivitaWithin B.rotationBundle s, 0⟩

omit [RegularModel X ⊤] [FiniteDimensional ℝ E] in
private theorem principal_apply :
    principalWithin B θ A dz s x =
      (dPlusW B θ A dz.A s x, (bg B θ s).diracWithin B A dz.v s x) :=
  rfl

omit [FiniteDimensional ℝ E] in
theorem principalWithin_congr (hx : x ∈ s) (hst : s =ᶠ[𝓝 x] t)
    (hθ : θ =ᶠ[𝓝[s] x] θ')
    (hA : A x = A' x)
    (hdz : dz =ᶠ[𝓝[s] x] dz') :
    principalWithin B θ A dz s x = principalWithin B θ' A' dz' t x := by
  have hθx := hθ.eq_of_nhdsWithin hx
  rw [principal_apply, principal_apply]
  refine Prod.ext (dPlusW_congr hx hst hθx hA ?_)
    (Equation.diracWithin_congr hx hst ?_ ?_ hA ?_)
  · exact hdz.mono fun _ => congrArg Prod.fst
  · exact hθx
  · exact Solder.leviCivitaWithin_congr hx hst hθ
  · exact hdz.mono fun _ => congrArg Prod.snd

omit [FiniteDimensional ℝ E] in
theorem principalWithin_eq_principalOp (hs : s ∈ 𝓝 x) :
    principalWithin B θ A dz s x = principalOp B θ A dz x :=
  principalWithin_congr (mem_of_mem_nhds hs) (eventuallyEqSet_univ.mpr hs)
    EventuallyEq.rfl rfl EventuallyEq.rfl

omit [FiniteDimensional ℝ E] in
theorem _root_.OAI.Yamabe.Manifolds.Bundle.AgreesWithin.principalW (h : B.AgreesWithin C s x)
    (hx : x ∈ s) :
    principalWithin B θ A dz s x = principalWithin C θ A dz s x := by
  rw [principal_apply, principal_apply, h.dPlusW hx, h.diracW hx]
  refine Prod.ext rfl (Equation.diracWithin_congr hx EventuallyEq.rfl ?_ ?_ rfl EventuallyEq.rfl)
  · rfl
  · change θ.leviCivitaWithin B.rotationBundle s x = θ.leviCivitaWithin C.rotationBundle s x
    have hb : B.rotationBundle.AgreesWithin C.rotationBundle s x := h.push SpinGaugeGroup.rot
    have ha := Bundle.AgreesWithin.hom (Bundle.AgreesWithin.rfl (P := tangentBundle X)) (hb.push (OrthogonalAction.rot SO4 E4))
    unfold Solder.leviCivitaWithin Solder.vectorLeviCivitaWithin
    rw [ha.covariantDerivativeWithin]

theorem principalWithin_mono (hx : x ∈ s) (hst : s ⊆ t) (hs : UniqueDiffOnLeaves s)
    (ht : UniqueDiffOnLeaves t)
    (hB : B.RegularWithin ⊤ t x)
    (hθ : B.rotationBundle.SmoothSolderWithin ⊤ θ t x)
    (hdz : B.configDifferences.SmoothSectionWithin 1 dz t x) :
    principalWithin B θ A dz s x = principalWithin B θ A dz t x := by
  have hA : ((tangentBundle X).hom B.gaugeAlgebraBundle).SmoothSectionWithin 1 dz.A t x := SmoothWithin.fst hdz
  have hv : B.positiveSpinors.SmoothSectionWithin 1 dz.v t x := SmoothWithin.snd hdz
  rw [principal_apply, principal_apply, dPlusW_mono hx hst hs ht hB hA,
    Equation.diracWithin_mono hx hst hs ht hB hv]
  refine Prod.ext rfl
    (Equation.diracWithin_congr (hst hx) EventuallyEq.rfl ?_ ?_ rfl EventuallyEq.rfl)
  · rfl
  · exact Solder.leviCivitaWithin_mono hx hs ht
      (mem_of_superset self_mem_nhdsWithin hst) (hθ.of_le le_top)

end Yamabe.Monopole

end
end OAI
