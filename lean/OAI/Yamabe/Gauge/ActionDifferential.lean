module

public import OAI.Yamabe.Gauge.AffineAction
public import OAI.Yamabe.Manifolds.Space.Basic
import Mathlib.Analysis.Calculus.MeanValue

namespace OAI

/-!
# Smoothness and differential formulas for affine actions
-/

@[expose] public section
noncomputable section
open Yamabe.Manifolds Set Filter Topology

namespace Yamabe.Gauge

variable {G E : Type*} [Group G] [TopologicalSpace G] [Space G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem exp_zero [LieGroup G] : Lie.exp G 0 = 1 := by
  simpa using (Lie.exp_add_smul G 0 0 0).symm

attribute [local simp] exp_zero

private theorem log_one [LieGroup G] : Lie.log G 1 = 0 := by
  simpa using (Lie.log_exp_ee G).self_of_nhds

namespace SmoothRepresentation

variable (ρ : SmoothRepresentation G E)

theorem smooth_pair : Smooth ⊤ (fun g => clePair (ρ.lin g)) :=
  (smooth_induced_iff isEmbedding_clePair.isInducing).mp ρ.lin.smooth

theorem smooth_lin : Smooth ⊤ (fun g => (ρ.lin g : E →L[ℝ] E)) :=
  ρ.smooth_pair.fst

theorem smooth_lin_apply : Smooth ⊤ (fun p : G × E => ρ.lin p.1 p.2) := by
  have h : Smooth ⊤ (fun p : (E →L[ℝ] E) × E => p.1 p.2) :=
    smooth_iff.mpr (contDiff_fst.clm_apply contDiff_snd)
  exact h.comp ((ρ.smooth_lin.comp smooth_fst).prodMk smooth_snd)

variable [LieGroup G]

def dL : E →L[ℝ] Lie G →L[ℝ] E :=
  (fderiv ℝ (fun ξ => (ρ.lin (Lie.exp G ξ) : E →L[ℝ] E)) 0).flip

theorem hasFDerivAt_lin :
    HasFDerivAt (fun ξ => (ρ.lin (Lie.exp G ξ) : E →L[ℝ] E)) ρ.dL.flip 0 :=
  ((smooth_iff.mp (ρ.smooth_lin.comp (Lie.smooth_exp G))).differentiable (by simp) 0).hasFDerivAt

theorem hasFDerivAt_dL (x : E) :
    HasFDerivAt (fun ξ => ρ.lin (Lie.exp G ξ) x) (ρ.dL x) 0 :=
  (ContinuousLinearMap.apply ℝ E x).hasFDerivAt.comp 0 ρ.hasFDerivAt_lin

@[simp]
theorem dL_apply (x : E) : ρ.dL x = ρ.d x := (ρ.hasFDerivAt_dL x).fderiv.symm

theorem hasFDerivAt_d (x : E) :
    HasFDerivAt (fun ξ => ρ.lin (Lie.exp G ξ) x) (ρ.d x) 0 := by
  rw [← ρ.dL_apply]
  exact ρ.hasFDerivAt_dL x

theorem smooth_d : Smooth ⊤ ρ.d := by
  rw [show ρ.d = ⇑ρ.dL from funext fun _ => (ρ.dL_apply _).symm]
  exact smooth_iff.mpr ρ.dL.contDiff

@[simp]
theorem d_zero : ρ.d 0 = 0 := by rw [← dL_apply, map_zero]

end SmoothRepresentation

namespace AffineAction

variable (a : AffineAction G E)

theorem act_sub_act (g : G) (x y : E) :
    a.act g x - a.act g y = a.lin g (x-y) := by simp [act]

theorem act_add (g : G) (x v : E) :
    a.act g (x+v) = a.act g x + a.lin g v := by
  simp only [act, map_add]
  exact add_right_comm _ _ _

theorem smooth_act : Smooth ⊤ (fun p : G × E => a.act p.1 p.2) :=
  (show Smooth ⊤ (fun p : E × E => p.1 + p.2) from
    smooth_iff.mpr (contDiff_fst.add contDiff_snd)).comp
    (a.smooth_lin_apply.prodMk (a.smooth_shift.comp smooth_fst))

theorem continuous_act : Continuous (fun p : G × E => a.act p.1 p.2) :=
  a.smooth_act.continuous

theorem hasFDerivAt_act (g : G) (x : E) :
    HasFDerivAt (a.act g) (a.lin g : E →L[ℝ] E) x :=
  (a.lin g).hasFDerivAt.add_const _

variable [LieGroup G]

theorem hasFDerivAt_velocity (x : E) :
    HasFDerivAt (fun ξ => a.act (Lie.exp G ξ) x) (a.velocity x) 0 :=
  ((smooth_iff.mp (a.smooth_act.comp ((Lie.smooth_exp G).prodMk (smooth_const (y := x))))).differentiable
    (by simp) 0).hasFDerivAt

theorem velocity_sub (x y : E) : a.velocity x - a.velocity y = a.d (x-y) := by
  have h := (a.hasFDerivAt_velocity x).sub (a.hasFDerivAt_velocity y)
  exact h.unique ((a.hasFDerivAt_d (x-y)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ => a.act_sub_act _ _ _))

theorem Regular.compact_velocity_sub {a : AffineAction G E} (ha : a.Regular) (x y : E) :
    IsCompactOperator (a.velocity x - a.velocity y) := by
  rw [a.velocity_sub]
  exact ha.compact_derivative _

theorem velocity_eq (x : E) : a.velocity x = a.d x + a.velocity 0 := by
  rw [← sub_eq_iff_eq_add, velocity_sub, sub_zero]

theorem smooth_velocity : Smooth ⊤ a.velocity := by
  rw [funext a.velocity_eq]
  exact smooth_iff.mpr (a.smooth_d.contDiff.add contDiff_const)

theorem continuous_velocity : Continuous a.velocity := a.smooth_velocity.continuous

theorem hasDerivAt_exp_smul (x : E) (ξ : Lie G) :
    HasDerivAt (fun t : ℝ => a.act (Lie.exp G (t • ξ)) x) (a.velocity x ξ) 0 := by
  have h : HasDerivAt (fun t : ℝ => t • ξ) ξ 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const ξ
  exact (a.hasFDerivAt_velocity x).comp_hasDerivAt_of_eq 0 h (zero_smul ℝ _).symm

theorem hasDerivAt_exp_smul' (x : E) (ξ : Lie G) (t : ℝ) :
    HasDerivAt (fun s : ℝ => a.act (Lie.exp G (s • ξ)) x)
      (a.lin (Lie.exp G (t • ξ)) (a.velocity x ξ)) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have h := (a.hasFDerivAt_act (Lie.exp G (t • ξ)) _).comp_hasDerivAt 0
    (a.hasDerivAt_exp_smul x ξ)
  simpa only [Function.comp_apply, zero_smul, exp_zero, one_act, zero_add,
    Lie.exp_add_smul, mul_act, ContinuousLinearEquiv.coe_coe] using hasDerivAt_iff_tendsto_slope_zero.mp h

theorem velocity_eq_zero_iff (x : E) (ξ : Lie G) :
    a.velocity x ξ = 0 ↔ ∀ t : ℝ, a.act (Lie.exp G (t • ξ)) x = x := by
  constructor
  · intro h t
    have hc := is_const_of_deriv_eq_zero
      (fun s => (a.hasDerivAt_exp_smul' x ξ s).differentiableAt)
      (fun s => by rw [(a.hasDerivAt_exp_smul' x ξ s).deriv, h, map_zero]) t 0
    simpa using hc
  · intro h
    rw [← (a.hasDerivAt_exp_smul x ξ).deriv]
    simp only [h, deriv_const']

theorem exp_act_of_velocity_eq_zero {x : E} {ξ : Lie G} (h : a.velocity x ξ = 0) :
    a.act (Lie.exp G ξ) x = x := by
  simpa using (a.velocity_eq_zero_iff _ _).mp h 1

theorem Free.injective_velocity {a : AffineAction G E} {x : E} (hx : a.Free x) :
    Function.Injective (a.velocity x) := by
  refine (injective_iff_map_eq_zero _).mpr fun ξ h => ?_
  have hc : Tendsto (fun t : ℝ => t • ξ) (𝓝 0) (𝓝 0) := by
    simpa using! (continuous_id.smul (continuous_const (y := ξ))).tendsto (0 : ℝ)
  obtain ⟨t, ht, he⟩ := (eventually_mem_nhdsWithin.and
    ((hc.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))).eventually (Lie.log_exp_ee G))).exists
  rw [hx ((a.velocity_eq_zero_iff _ _).mp h t), log_one] at he
  exact (smul_eq_zero.mp he.symm).resolve_left ht

theorem compact_velocity_sub (ha : a.toSmoothRepresentation.CompactDerivative) (x y : E) :
    IsCompactOperator (a.velocity x - a.velocity y) := by
  rw [a.velocity_sub]
  exact ha _

theorem velocity_add (x v : E) : a.velocity (x+v) = a.velocity x + a.d v := by
  rw [add_comm, add_comm (a.velocity x), ← sub_eq_iff_eq_add, velocity_sub, add_sub_cancel_right]

theorem velocity_line (x y : E) (s : ℝ) :
    a.velocity ((1-s) • x + s • y) = (1-s) • a.velocity x + s • a.velocity y := by
  rw [sub_smul, one_smul, sub_add_eq_add_sub, add_sub_assoc, ← smul_sub,
    velocity_add, ← SmoothRepresentation.dL_apply, map_smul, SmoothRepresentation.dL_apply, ← velocity_sub,
    smul_sub, sub_smul, one_smul, sub_add_eq_add_sub, add_sub_assoc]

end AffineAction
namespace AffineAction

theorem Free.act {a : AffineAction G E} {x : E} (hx : a.Free x) (g : G) :
    a.Free (a.act g x) := by
  intro h hh
  have h₁ : g⁻¹ * (h*g) = 1 := hx (by rw [a.mul_act, a.mul_act, hh, inv_act_act])
  simpa using congrArg (fun k => (g * k) * g⁻¹) h₁

@[simp]
theorem free_act (a : AffineAction G E) (g : G) (x : E) : a.Free (a.act g x) ↔ a.Free x :=
  ⟨fun h => by simpa using h.act g⁻¹, fun h => h.act g⟩

theorem Stable.mem_iff {a : AffineAction G E} {s : Set E} (hs : a.Stable s) (g : G) (x : E) :
    a.act g x ∈ s ↔ x ∈ s :=
  ⟨fun h => by simpa using hs g⁻¹ h, fun h => hs g h⟩

theorem Stable.preimage_image {a : AffineAction G E} {s : Set E} (hs : a.Stable s) :
    a.orbitProjection ⁻¹' (a.orbitProjection '' s) = s := by
  ext x
  refine ⟨?_, fun h => mem_image_of_mem _ h⟩
  rintro ⟨y, hy, h⟩
  obtain ⟨g,rfl⟩ := a.q_eq_q.mp h
  exact hs g hy

theorem stable_preimage (a : AffineAction G E) (s : Set a.OrbitSpace) :
    a.Stable (a.orbitProjection ⁻¹' s) :=
  fun g x hx => by rwa [mem_preimage, q_act]

theorem stable_free (a : AffineAction G E) : a.Stable {x | a.Free x} :=
  fun g _ hx => Free.act hx g

end AffineAction

@[ext]
theorem SmoothRepresentation.ext {ρ σ : SmoothRepresentation G E}
    (h : ∀ g x, ρ.lin g x = σ.lin g x) : ρ = σ := by
  have he : ρ.lin = σ.lin := by ext; apply h
  cases ρ; cases σ; cases he; rfl

theorem AffineAction.act_zero (a : AffineAction G E) (g : G) :
    a.act g 0 = a.shift g := by simp [AffineAction.act]

@[ext]
theorem AffineAction.ext {a b : AffineAction G E} (h : ∀ g x, a.act g x = b.act g x) : a = b := by
  have sh : a.shift = b.shift := funext fun g => by
    rw [← AffineAction.act_zero, h, AffineAction.act_zero]
  have lin : a.toSmoothRepresentation = b.toSmoothRepresentation := SmoothRepresentation.ext fun g x => by
    simpa only [AffineAction.act, sh, add_left_inj] using h g x
  cases a; cases b; cases lin; cases sh; rfl

namespace AffineAction

variable (a : AffineAction G E) [LieGroup G]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem hasFDerivAt_exp_act {x : F} {f : F → Lie G} {f' : F →L[ℝ] Lie G}
    {u : F → E} {u' : F →L[ℝ] E} (hf : HasFDerivAt f f' x) (hu : HasFDerivAt u u' x)
    (h : f x = 0) :
    HasFDerivAt (fun y => a.act (Lie.exp G (f y)) (u y))
      (a.velocity (u x) ∘L f' + u') x := by
  have hv := a.hasFDerivAt_velocity (u x)
  have hl := a.hasFDerivAt_lin
  rw [← h] at hv hl
  have h₁ := hv.comp x hf
  have h₂ := (hl.comp x hf).clm_apply (hu.sub_const (u x))
  simp only [Function.comp_apply, h, exp_zero, map_one, sub_self, map_zero, add_zero] at h₂
  refine (h₁.add h₂).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  change _ = a.act _ _ + a.lin _ _
  rw [← a.act_add, add_sub_cancel]

end AffineAction

end Yamabe.Gauge

end

end

end OAI
