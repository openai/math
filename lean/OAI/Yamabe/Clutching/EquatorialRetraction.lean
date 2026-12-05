module

public import OAI.Yamabe.Clutching.NullHomotopy
public import OAI.Yamabe.Clutching.LocalFrames
public import OAI.Yamabe.RoundSphere.Transition
public import OAI.Yamabe.Monopole.QuaternionGroup
import OAI.Yamabe.Manifolds.Smooth.Operations

namespace OAI

/-! Smooth radial deformation to equator. -/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Yamabe.Clutching.Classification

open Manifolds RoundSphere
open Set Filter Topology

open Monopole
open scoped Quaternion

/-- Unit sphere embedding. -/
def sphereCoordinates (q : Sp1) : E4 :=
  E4.quat.symm q

theorem smooth_north : Smooth ⊤ sphereCoordinates :=
  (Smooth.of_contDiff E4.quat.symm.toContinuousLinearEquiv.contDiff).comp Sp1.smooth_coe

theorem norm_north (q : Sp1) : ‖sphereCoordinates q‖ = 1 :=
  (E4.quat.symm.norm_map _).trans (Sp1.norm_coe q)

theorem north_ne (q : Sp1) : sphereCoordinates q ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_north]
  exact one_ne_zero

theorem hat_north (q : Sp1) : unitQuaternion (sphereCoordinates q) = q := by
  apply Sp1.ext
  rw [coe_unitQuaternion (north_ne _), norm_north, inv_one, one_smul]
  exact E4.quat.apply_symm_apply _

theorem hat_smoothOn : SmoothOn ⊤ unitQuaternion {0}ᶜ := by
  apply (smoothOn_induced_iff Sp1.isometry_coe.isEmbedding.isInducing).mpr
  exact fun _ hx =>
    (SmoothAt.of_contDiffOn contDiffOn_coe_unitQuaternion (isOpen_compl_singleton.mem_nhds hx)).smoothWithin

/-- One chart and contractibility away from its center. -/
structure RadialChart (X : Type) [TopologicalSpace X] [Space X] where
  e : E4 → X
  inv : X → E4
  left : Function.LeftInverse inv e
  sm : Smooth ⊤ e
  inv_smoothOn : SmoothOn ⊤ inv (range e)
  isOpen : IsOpen (range e)
  outside : SmoothlyContractible {e 0}ᶜ

variable {X : Type} [TopologicalSpace X] [Space X]

namespace RadialChart

variable (w : RadialChart X)

abbrev chartImage : Set X := range w.e
abbrev punctured : Set X := {w.e 0}ᶜ
abbrev overlap : Set X := w.chartImage ∩ w.punctured

theorem outOpen [T1Space X] : IsOpen w.punctured :=
  isOpen_compl_singleton

theorem cover : w.chartImage ∪ w.punctured = univ := by
  apply eq_univ_of_forall
  intro x
  by_cases hx : x = w.e 0
  · exact Or.inl ⟨_, hx.symm⟩
  · exact Or.inr hx

theorem inside : SmoothlyContractible w.chartImage :=
  SmoothlyContractible.ball w.left w.sm w.inv_smoothOn

theorem right {x} (hx : x ∈ w.chartImage) : w.e (w.inv x) = x := by
  obtain ⟨y, rfl⟩ := hx
  rw [w.left y]

theorem maps : MapsTo w.e {0}ᶜ w.overlap :=
  fun _ hx => ⟨mem_range_self _, fun h => hx (w.left.injective h)⟩

theorem inv_maps : MapsTo w.inv w.overlap {0}ᶜ := by
  intro x hx (he : w.inv x = 0)
  exact hx.2 ((w.right hx.1).symm.trans (congrArg w.e he))

def direction : X → Sp1 := unitQuaternion ∘ w.inv
def equator : Sp1 → X := w.e ∘ sphereCoordinates

theorem direction_smoothOn : SmoothOn ⊤ w.direction w.overlap :=
  hat_smoothOn.comp (w.inv_smoothOn.mono inter_subset_left) w.inv_maps

theorem direction_e (x : E4) : w.direction (w.e x) = unitQuaternion x :=
  congrArg unitQuaternion (w.left x)

theorem equator_smooth : Smooth ⊤ w.equator :=
  w.sm.comp smooth_north

theorem equator_mem (q : Sp1) : w.equator q ∈ w.overlap :=
  w.maps (north_ne q)

theorem direction_equator (q : Sp1) : w.direction (w.equator q) = q :=
  (w.direction_e _).trans (hat_north q)

/-- Radial homotopy onto equator. -/
def radial (p : ℝ × X) : X :=
  w.e ((1 - p.1) • w.inv p.2 + p.1 • sphereCoordinates (w.direction p.2))

theorem radial_zero {x} (hx : x ∈ w.overlap) : w.radial (0,x) = x := by
  simp only [radial, sub_zero, one_smul, zero_smul, add_zero, w.right hx.1]

theorem radial_one (x) : w.radial (1,x) = w.equator (w.direction x) := by
  simp only [radial, sub_self, zero_smul, one_smul, zero_add]
  rfl

theorem radial_smoothOn : SmoothOn ⊤ w.radial (Icc 0 1 ×ˢ w.overlap) :=
  w.sm.comp_smoothOn (((smoothOn_const.sub smoothOn_fst).smul (w.inv_smoothOn.comp smoothOn_snd fun _ hp => hp.2.1)).add
    (smoothOn_fst.smul (smooth_north.comp_smoothOn (w.direction_smoothOn.comp smoothOn_snd fun _ hp => hp.2))))

theorem radial_maps : MapsTo w.radial (Icc 0 1 ×ˢ w.overlap) w.overlap := by
  rintro ⟨t,x⟩ ⟨ht, hx⟩
  have hn : w.inv x ≠ 0 := w.inv_maps hx
  unfold radial
  apply w.maps
  change (1 - t) • w.inv x + t • E4.quat.symm (unitQuaternion (w.inv x)) ≠ 0
  rw [coe_unitQuaternion hn, map_smul, E4.quat.symm_apply_apply, smul_smul, ← add_smul]
  refine smul_ne_zero (ne_of_gt ?_) hn
  rcases ht.1.eq_or_lt with hr|hr
  · rw [show t = 0 from hr.symm]
    rw [sub_zero, zero_mul, add_zero]
    exact one_pos
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.2)
    (mul_pos hr (inv_pos.mpr (norm_pos_iff.mpr hn)))

variable {G : Type} [Group G] [TopologicalSpace G] [Space G] {P : Bundle X G}

def Presents (P : Bundle X G) (f : Sp1 → G) : Prop :=
  HasTransition P w.chartImage w.punctured (f ∘ w.direction)

variable [SmoothGroup G]

theorem presents_smooth {f} (h : w.Presents P f) : Smooth ⊤ f := by
  have hh := (HasTransition.so h).comp (w.equator_smooth.smoothOn (s := univ)) (fun q _ => w.equator_mem q)
  simpa only [Function.comp_def, direction_equator, smoothOn_univ] using hh

variable [T1Space X] [HasSmoothBumps ⊤ X]

/-- Reduce transitions to the equator. -/
theorem presents_of_hasTransition {u} (h : HasTransition P w.chartImage w.punctured u) :
    w.Presents P (u ∘ w.equator) :=
  h.adjust w.isOpen (mem_range_self _) (h.so.comp w.radial_smoothOn w.radial_maps)
    (fun _x hx => congrArg u (w.radial_zero hx))
    (fun x _ => congrArg u (w.radial_one x))

theorem presents_homotopic {f g} (h : w.Presents P f)
    {H : ℝ × Sp1 → G} (hH : Smooth ⊤ H)
    (h₀ : ∀ q, H (0,q) = f q) (h₁ : ∀ q, H (1,q) = g q) :
    w.Presents P g :=
  HasTransition.adjust h w.isOpen (mem_range_self _)
    (hH.comp_smoothOn (smoothOn_fst.prodMk (w.direction_smoothOn.comp smoothOn_snd fun _ hp => hp.2)))
    (fun x _ => h₀ (w.direction x)) (fun x _ => h₁ (w.direction x))

end RadialChart
end Yamabe.Clutching.Classification

end

end

end OAI
