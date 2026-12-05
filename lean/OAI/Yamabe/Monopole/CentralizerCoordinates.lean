module
public import OAI.Yamabe.Monopole.TorusExp
public import OAI.Yamabe.Monopole.TorusSmooth
public import OAI.Yamabe.Manifolds.Lie.FiniteProduct
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import OAI.Yamabe.Manifolds.Smooth.LinearMaps

namespace OAI

/-!
# Lie coordinates on centralizer groups

Our logarithm is simply ambient logarithm followed by orthogonal projection
to the subspace; near identity the projection has no effect.
-/
@[expose] public noncomputable section
namespace Yamabe.Monopole
open Manifolds
open scoped Topology

namespace CentralizerGroup

variable (s : Finset (Fin 3))

theorem exp_mem (x : CentralizerAlgebra s) :
    Lie.exp GaugeGroup (x : GaugeAlgebra) ∈ Centralizer s := by
  apply (Centralizer.proj_mem s (Lie.exp CoveringGaugeGroup (x : GaugeAlgebra))).mpr
  intro i hi
  have e : GaugeAlgebra.pr i x = (x : GaugeAlgebra) (.inl (i,0)) • ImaginaryQuaternion.Z := by
    ext h
    by_cases hh : h = 0
    · subst h; simp [ImaginaryQuaternion.Z]
    · simp [ImaginaryQuaternion.Z, hh, mem_CenLie.mp x.property i hi h hh]
  rw [CoveringGaugeGroup.pr_exp]
  change Sp1.exp (GaugeAlgebra.pr i x) ∈ _
  rw [e, ← Sp1.diag_exp]
  exact ⟨_,rfl⟩

def exp (x : CentralizerAlgebra s) : CentralizerGroup s :=
  mk _ (exp_mem s x)

theorem smooth_exp : Smooth ⊤ (exp s) :=
  smooth_iff.mpr ((Lie.smooth_exp GaugeGroup).comp (smooth_id.clm (CentralizerAlgebra s).subtypeL))

def log (x : CentralizerGroup s) : CentralizerAlgebra s :=
  (CentralizerAlgebra s).orthogonalProjectionOnto (Lie.log GaugeGroup x)

theorem sa_log : SmoothAt ⊤ (log s) 1 :=
  ((show SmoothAt ⊤ (Lie.log GaugeGroup) ((1 : CentralizerGroup s) : GaugeGroup) from Lie.smoothAt_log GaugeGroup).comp
    smooth_val.smoothAt).clm _

theorem log_exp : ∀ᶠ x in 𝓝 (0 : CentralizerAlgebra s), log s (exp s x) = x := by
  filter_upwards [((CentralizerAlgebra s).subtypeL.continuous.tendsto 0).eventually (Lie.log_exp_ee GaugeGroup)]
    with x hx
  change Lie.log GaugeGroup (exp s x) = (x : GaugeAlgebra) at hx
  rw [log, hx]; exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self x

theorem exp_log : ∀ᶠ x in 𝓝 (1 : CentralizerGroup s), exp s (log s x) = x := by
  have hv : Filter.Tendsto val (𝓝 (1 : CentralizerGroup s)) (𝓝 1) := isometry_val.continuous.tendsto 1
  have hl := (Lie.continuousAt_log GaugeGroup).tendsto
  rw [Lie.log_one] at hl
  filter_upwards [hv.eventually (Lie.exp_log_ee GaugeGroup),
    (hl.comp hv).eventually (eventually_exp_mem_Cen s)] with x hx hm
  have hlx : Lie.log GaugeGroup x ∈ CentralizerAlgebra s := hm.mp (show Lie.exp GaugeGroup (Lie.log GaugeGroup x) ∈ Centralizer s by
    rw [hx]; exact x.val_mem)
  have hp : log s x = ⟨_,hlx⟩ :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (K := CentralizerAlgebra s) ⟨_,hlx⟩
  rw [hp]; exact ext hx

instance : Unparameterized (CentralizerGroup s) :=
  show Unparameterized (Centralizer s) from inferInstance

@[reducible] instance : LieGroup (CentralizerGroup s) :=
  LieGroup.of {
    toSmoothGroup := inferInstance
    toUnparameterized := inferInstance
    Lie := CentralizerAlgebra s
    exp := exp s
    log := log s
    smooth_exp := smooth_exp s
    smoothAt_log := sa_log s
    log_exp_eventually := log_exp s
    exp_log_eventually := exp_log s
    exp_add_smul u v x := ext (Lie.exp_add_smul GaugeGroup u v x)
  }

example : FiniteDimensional ℝ (Lie (CentralizerGroup s)) := inferInstance
example : FiniteDimensional ℝ (Lie (CentralizerGroup ∅)) := inferInstance

theorem dLie_sub : (sub s).dLie = (CentralizerAlgebra s).subtypeL :=
  SmoothGroupHom.dLie_unique _ _ fun _ => rfl

theorem val_exp (x : CentralizerAlgebra s) :
    (Lie.exp (CentralizerGroup s) x : GaugeGroup) = Lie.exp GaugeGroup x := rfl

theorem dLie_incl {s s' : Finset (Fin 3)} (h : s ⊆ s') :
    (incl h).dLie = (Submodule.inclusion (CentralizerAlgebra.mono h)).toContinuousLinearMap :=
  SmoothGroupHom.dLie_unique _ _ fun _ => rfl

theorem dLie_diag :
    (diag s).dLie = TorusAngles.lie.codRestrict (CentralizerAlgebra s) (fun t => t.lie_mem s) :=
  SmoothGroupHom.dLie_unique _ _ fun t => ext (congrArg GaugeGroup.proj0 (exp_lift_lie t).symm)

theorem coe_dLie_diag (t : TorusAngles) :
    ((diag s).dLie t : GaugeAlgebra) = TorusAngles.lie t := by rw [dLie_diag]; rfl

theorem bijective_dLie_diag : Function.Bijective (diag ∅).dLie := by
  constructor
  · intro x y h
    apply TorusAngles.lie_injective
    rw [← coe_dLie_diag ∅, ← coe_dLie_diag ∅, h]
  · intro x
    have hx : (x : GaugeAlgebra) ∈ TorusAngles.lie.range := CentralizerAlgebra.empty ▸ x.property
    rcases hx with ⟨t,ht⟩
    exact ⟨t,Subtype.ext ((coe_dLie_diag _ t).trans ht)⟩

@[no_expose] def diagLieEquiv : TorusAngles ≃L[ℝ] CentralizerAlgebra ∅ :=
  (LinearEquiv.ofBijective (diag ∅).dLie.toLinearMap bijective_dLie_diag).toContinuousLinearEquiv

theorem diagLieEquiv_apply (t : TorusAngles) :
    diagLieEquiv t = (diag ∅).dLie t := by rfl

end CentralizerGroup

theorem DiagonalTorus.dLie_liftG : DiagonalTorus.liftG.dLie = TorusAngles.lie :=
  SmoothGroupHom.dLie_unique _ _ fun t => (exp_lift_lie t).symm

theorem DiagonalTorus.dLie_gauG : DiagonalTorus.gauG.dLie = TorusAngles.lie :=
  SmoothGroupHom.dLie_unique _ _ fun t => congrArg GaugeGroup.proj0 (exp_lift_lie t).symm

end Yamabe.Monopole

end

end OAI
