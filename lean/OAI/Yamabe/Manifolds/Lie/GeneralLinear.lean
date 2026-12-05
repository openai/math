module

public import OAI.Yamabe.Manifolds.LieData.Construction
public import OAI.Yamabe.Manifolds.Smooth.Operations
public import OAI.Yamabe.Manifolds.Banach.BanachLog
public import OAI.Yamabe.Manifolds.BundleLinearEquiv

namespace OAI

@[expose] public section
noncomputable section
open Filter Topology
open scoped Yamabe.NormedInstances

namespace Yamabe.Manifolds

section Units

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

namespace Banach

theorem smooth_exp : Smooth ⊤ (NormedSpace.exp : A → A) :=
  smooth_iff.mpr exp_cd

theorem smoothAt_log : SmoothAt ⊤ log (1 : A) := by
  have h := (log_cda (A := A)).eventually (by simp)
  exact .of_contDiffOn (fun _ hx => ((show ContDiffAt _ _ _ _ from hx).of_le
    le_top).contDiffWithinAt) h

end Banach

instance : Space Aˣ := Space.induced _ Units.continuous_val

instance : Unparameterized Aˣ := ⟨fun _ _ => rfl⟩

variable {X : Type*} [TopologicalSpace X] [Space X] {n : ℕ∞} {s : Set X} {x : X} {f : X → Aˣ}

theorem smoothWithin_units_iff : SmoothWithin n f s x ↔ SmoothWithin n (fun y => (f y : A)) s x :=
  smoothWithin_induced_iff Units.isOpenEmbedding_val.isInducing

theorem smoothAt_units_iff : SmoothAt n f x ↔ SmoothAt n (fun y => (f y : A)) x :=
  smoothWithin_units_iff

theorem smoothOn_units_iff : SmoothOn n f s ↔ SmoothOn n (fun y => (f y : A)) s :=
  forall_congr' fun _ => forall_congr' fun _ => smoothWithin_units_iff

theorem smooth_units_iff : Smooth n f ↔ Smooth n (fun y => (f y : A)) :=
  forall_congr' fun _ => smoothAt_units_iff

@[jet] theorem SmoothWithin.units_val (h : SmoothWithin n f s x) : SmoothWithin n (fun y => (f y : A)) s x :=
  smoothWithin_units_iff.mp h

instance : SmoothGroup Aˣ where
  smooth_mul := smooth_units_iff.mpr ((smooth_units_iff.mp smooth_id.fst).mul (smooth_units_iff.mp smooth_id.snd))
  smooth_inv := by
    apply smooth_units_iff.mpr
    simp_rw [← Ring.inverse_unit]
    intro x
    have h := (contDiffAt_ringInverse ℝ (n := ⊤) x).eventually (by simp)
    have a : SmoothAt ⊤ Ring.inverse (x : A) := .of_contDiffOn (fun _ hx =>
      ((show ContDiffAt _ _ _ _ from hx).of_le le_top).contDiffWithinAt) h
    exact a.comp (smoothAt_units_iff.mp smoothAt_id)

@[reducible]
instance : LieGroup Aˣ :=
  LieGroup.of {
    toSmoothGroup := inferInstance
    toUnparameterized := inferInstance
    Lie := A
    exp := Banach.expUnit
    log := fun u => Banach.log (u : A)
    smooth_exp := smooth_units_iff.mpr Banach.smooth_exp
    smoothAt_log := Banach.smoothAt_log.comp_of_eq (smoothAt_units_iff.mp smoothAt_id) rfl
    log_exp_eventually := Banach.eventually_log_exp
    exp_log_eventually := by
      have hc : Tendsto (fun g : Aˣ => (g : A)) (𝓝 1) (𝓝 1) := Units.continuous_val.tendsto 1
      exact (hc.eventually Banach.eventually_exp_log).mono fun _ h => Units.ext h
    exp_add_smul := fun s t x => Units.ext (Banach.exp_scale s t x)
  }

theorem Lie.exp_units (x : A) : (Lie.exp Aˣ x : A) = NormedSpace.exp x := rfl

theorem Lie.log_units (u : Aˣ) : Lie.log Aˣ u = Banach.log (u : A) := rfl

end Units

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

local notation "GL" => E ≃L[ℝ] E
local notation "A" => E →L[ℝ] E

@[reducible]
instance : LieGroup (E ≃L[ℝ] E) :=
  LieGroup.of {
    toSmoothGroup := inferInstance
    toUnparameterized := inferInstance
    Lie := A
    exp := fun x => ContinuousLinearEquiv.unitsEquiv ℝ E (Banach.expUnit x)
    log := fun g => Banach.log (g : A)
    smooth_exp := smooth_cle_iff.mpr Banach.smooth_exp
    smoothAt_log := Banach.smoothAt_log.comp_of_eq smoothAt_id.cle_coe rfl
    log_exp_eventually := Banach.eventually_log_exp
    exp_log_eventually := by
      have hc : Tendsto (fun g : GL => (g : A)) (𝓝 1) (𝓝 1) := continuous_cle_coe.tendsto 1
      exact (hc.eventually Banach.eventually_exp_log).mono fun _ h =>
        ContinuousLinearEquiv.coe_injective h
    exp_add_smul := fun s t x => ContinuousLinearEquiv.coe_injective (Banach.exp_scale s t x)
  }

theorem Lie.exp_gl (x : E →L[ℝ] E) :
    (Lie.exp (E ≃L[ℝ] E) x : E →L[ℝ] E) = NormedSpace.exp x := rfl

theorem Lie.log_gl (g : E ≃L[ℝ] E) :
    Lie.log (E ≃L[ℝ] E) g = Banach.log (g : E →L[ℝ] E) := rfl

end Yamabe.Manifolds

end

end

end OAI
