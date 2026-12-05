module

public import OAI.Yamabe.Elliptic.FirstOrderBasic
public import OAI.Yamabe.Manifolds.BundleTangent
import OAI.Yamabe.Manifolds.BundleTangentRegularity
import OAI.Yamabe.Manifolds.Bundle.SectionTests
import Mathlib.Analysis.Calculus.FDeriv.Mul

namespace OAI

/-!
# Regularity of differential operators

A smoothly varying operator has smooth symbol, as a section of a vector
bundle; and it takes C^(n+1) families to C^n families.
Both are local statements. We work in frames, applying `leibniz_clm`.

We also show an operator with zero symbol is given by a bundle morphism.
-/

public section
noncomputable section

set_option maxSynthPendingDepth 8

namespace Yamabe.Elliptic

open Manifolds
open Filter Set
open scoped Topology NormedInstances

variable {X E : Type*} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

variable {P : VectorBundle X V} {Q : VectorBundle X W}
variable {T : Type*} [TopologicalSpace T] [Space T]
variable {x : X} {s : Set T}

variable [RegularModel X ⊤]
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

open ContinuousLinearMap

/-! ### Smoothness of the symbol -/

namespace FirstOrderFamilyOn

variable {D : T → (X → V) → X → W} {σ : T → X → (E →L[ℝ] ℝ) → V → W}
variable (h : FirstOrderFamilyOn P Q D σ s)
include h

/-- Smoothness of the lifted symbol as a bundle morphism. -/
theorem symbolLift_smooth (hP : P.Regular ⊤) :
    ((((tangentBundle X).pull Prod.snd).hom (P.pull Prod.snd)).hom (Q.pull Prod.snd)).SmoothSectionOn ⊤
      (fun z => symbolLift (σ z.1 z.2)) (s ×ˢ univ) := by
  rintro ⟨t,x⟩ ⟨ht,-⟩
  -- Test on frame inputs based at x.
  apply Bundle.smoothSectionWithin_hom_iff.mpr
  intro A
  have he : ((1 : VectorBundle X V).hom P).SmoothSectionAt ⊤
      (fun y => (P.frame x y).toContinuousLinearMap) x :=
    Bundle.smoothFrameAt_frame.smoothBundleMapAt.smoothSectionAt
  have hea := he.clm_comp (va_one_hom_const A)
  refine (h.symbolLift_diff_smooth hP ht hea (smoothAt_coord_self x)).congr_of_eventuallyEq_of_mem
    (Filter.EventuallyEq.symm ?_) ⟨ht, mem_univ _⟩
  have hsnd : Tendsto Prod.snd (𝓝[s ×ˢ univ] (t,x)) (𝓝 x) :=
    continuous_snd.continuousWithinAt
  filter_upwards [hsnd (chartSource_mem x)] with z hz
  change z.2 ∈ chartSource x at hz
  rw [Bundle.frame_hom, Bundle.frame_pull, Bundle.frame_pull]
  rw [tangentBundle_frame hz]
  rfl

theorem symbolBilinear_smooth (hP : P.Regular ⊤) :
    (((tangentBundle X).pull Prod.snd).dual.hom ((P.pull Prod.snd).hom (Q.pull Prod.snd))).SmoothSectionOn ⊤
      (fun z => symbolBilinear (σ z.1 z.2)) (s ×ˢ univ) := by
  intro z hz
  apply Bundle.smoothSectionWithin_hom_iff_apply.mpr
  intro ξ hξ
  apply Bundle.smoothSectionWithin_hom_iff_apply.mpr
  intro v hv
  simp_rw [symbolBilinear_apply_def]
  apply (h.symbolLift_smooth hP _ hz).clm_apply
  apply Bundle.smoothSectionWithin_hom_iff_apply.mpr
  intro w hw
  exact hv.smul (Bundle.smoothSectionWithin_one.mp (hξ.clm_apply hw))

/-- The symbol on sections preserves regularity. -/
theorem sym_regular (hP : P.Regular ⊤)
    {n : ℕ∞} {t} (ht : t ∈ s)
    {ξ : T × X → E →L[ℝ] ℝ} {u : T × X → V}
    (hξ : ((tangentBundle X).pull Prod.snd).dual.SmoothSectionWithin n ξ (s ×ˢ univ) (t,x))
    (hu : (P.pull Prod.snd).SmoothSectionWithin n u (s ×ˢ univ) (t,x)) :
    (Q.pull Prod.snd).SmoothSectionWithin n (fun z => σ z.1 z.2 (ξ z) (u z)) (s ×ˢ univ) (t,x) := by
  have hL := (h.symbolBilinear_smooth hP (t,x) ⟨ht, mem_univ _⟩).of_le (le_top (a := n))
  refine ((hL.clm_apply hξ).clm_apply hu).congr_of_eventuallyEq_of_mem
    (Filter.EventuallyEq.symm ?_) ⟨ht, mem_univ _⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (h.op hz.1).symbolBilinear_apply _ _ _

end FirstOrderFamilyOn

/-! ### Regularity -/

namespace FirstOrderFamilyOn

variable {D : T → (X → V) → X → W} {σ : T → X → (E →L[ℝ] ℝ) → V → W}
variable (h : FirstOrderFamilyOn P Q D σ s)
include h

/-- Joint regularity. -/
theorem regular (hP : P.Regular ⊤)
    {n : ℕ∞} {t} (ht : t ∈ s)
    {u : T → X → V}
    (hu : (P.pull Prod.snd).SmoothSectionWithin (n+1) (Function.uncurry u) (s ×ˢ univ) (t,x)) :
    (Q.pull Prod.snd).SmoothSectionWithin n
      (fun z => D z.1 (u z.1) z.2) (s ×ˢ univ) (t,x) := by
  let a := s ×ˢ (univ : Set X)
  have ha : (t,x) ∈ a := ⟨ht, mem_univ _⟩
  let e (y : X) := (P.frame x y).toContinuousLinearMap
  let w (z : T × X) := (P.frame x z.2).symm (u z.1 z.2)
  have he : ((1 : VectorBundle X V).hom P).SmoothSectionAt ⊤ e x :=
    Bundle.smoothFrameAt_frame.smoothBundleMapAt.smoothSectionAt
  have hw : SmoothWithin (n+1) w a (t,x) := hu.smoothWithin
  have hdw : (((tangentBundle X).pull Prod.snd).hom (1 : VectorBundle (T × X) V)).SmoothSectionWithin n
      (fun z => diff (fun y => w (z.1,y)) z.2) a (t,x) := by
    have hw' := hw.smoothSectionWithin_diffWithin_right le_rfl ha uniqueDiffOnLeaves_univ
    rw [tangentBundle_self, Bundle.pull_one] at hw'
    exact hw'
  have hea : ((1 : VectorBundle (T × X) V).hom (P.pull Prod.snd)).SmoothSectionWithin n
      (fun z => e z.2) a (t,x) := by
    have hea := (he.of_le (le_top (a := n))).pull_smoothWithin (y := (t,x)) (r := a) smoothWithin_snd
    rw [← Bundle.hom_pull, Bundle.pull_one] at hea
    exact hea
  have hL := (h.symbolLift_smooth hP _ ha).of_le (le_top (a := n))
  have hB := (h.opMap_smooth_fixed hP ht he).of_le (le_top (a := n))
  refine ((hB.clm_apply (Bundle.smoothSectionWithin_one.mpr (hw.of_le le_self_add))).add
    (hL.clm_apply (hea.clm_comp hdw))).congr_of_eventuallyEq_of_mem (Filter.EventuallyEq.symm ?_) ha
  have hsnd : Tendsto Prod.snd (𝓝[a] (t,x)) (𝓝 x) := continuous_snd.continuousWithinAt
  filter_upwards [self_mem_nhdsWithin, hw.eventually,
    hsnd.eventually (he.eventually (Bundle.regular_one.hom hP _))] with ⟨p,y⟩ hz hwy hey
  have hy : SmoothAt 1 (fun b => w (p,b)) y :=
    (hwy.of_le le_add_self).comp (f := fun b => (p,b)) (x := y) (smoothWithin_const.prodMk smoothWithin_id)
      (fun _ _ => ⟨hz.1, mem_univ _⟩)
  have eq : u p = (fun b => e b (w (p,b))) :=
    funext fun b => ((P.frame x b).apply_symm_apply _).symm
  refine ((h.op hz.1).leibniz_clm (hey.of_le le_top) hy).symm.trans ?_
  rw [← eq]

variable {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] {P' : VectorBundle X V'}

/-- Precompose with a smoothly varying bundle morphism. -/
theorem pre (hP : P.Regular ⊤) {f : T → X → V' →L[ℝ] V}
    (hf : ((P'.hom P).pull Prod.snd).SmoothSectionOn ⊤ (Function.uncurry f) (s ×ˢ univ)) :
    FirstOrderFamilyOn P' Q (fun t u => D t (fun y => f t y (u y)))
      (fun t y ξ v => σ t y ξ (f t y v)) s where
  op ht := (h.op ht).pre (vsm_slice hf ht)
  smooth {t} ht {x u} hu := by
    rw [← Bundle.hom_pull] at hf
    have hf' : ((P'.pull Prod.snd).hom (P.pull Prod.snd)).SmoothSectionWithin ⊤
        (Function.uncurry f) (s ×ˢ univ) (t,x) :=
      hf _ ⟨ht, mem_univ _⟩
    exact h.regular (n := ⊤) hP ht (u := fun p y => f p y (u y))
      (hf'.clm_apply (hu.pull_smoothWithin smoothWithin_snd))

end FirstOrderFamilyOn

namespace FirstOrder

variable {D : (X → V) → X → W} {σ : X → (E →L[ℝ] ℝ) → V → W}
variable (h : FirstOrder P Q D σ)
include h

theorem symbolLift_smooth (hP : P.Regular ⊤) :
    (((tangentBundle X).hom P).hom Q).SmoothSection ⊤ (fun y => symbolLift (σ y)) := by
  apply vsm_slice (u := fun _ y => symbolLift (σ y)) _ (mem_univ (0:ℝ))
  rw [← Bundle.hom_pull, ← Bundle.hom_pull]
  exact h.family.symbolLift_smooth hP

theorem symbolBilinear_smooth (hP : P.Regular ⊤) :
    ((tangentBundle X).dual.hom (P.hom Q)).SmoothSection ⊤ (fun y => symbolBilinear (σ y)) := by
  apply vsm_slice (u := fun _ y => symbolBilinear (σ y)) _ (mem_univ (0:ℝ))
  rw [Bundle.dual, ← Bundle.hom_pull, ← Bundle.hom_pull, ← Bundle.hom_pull, Bundle.pull_one]
  exact h.family.symbolBilinear_smooth hP

theorem sym_regular (hP : P.Regular ⊤) {n : ℕ∞}
    {ξ : X → E →L[ℝ] ℝ} {u : X → V}
    (hξ : (tangentBundle X).dual.SmoothSectionAt n ξ x)
    (hu : P.SmoothSectionAt n u x) :
    Q.SmoothSectionAt n (fun y => σ y (ξ y) (u y)) x := by
  simp_rw [← h.symbolBilinear_apply]
  exact (((h.symbolBilinear_smooth hP x).of_le le_top).clm_apply hξ).clm_apply hu

/-- An operator takes C^(n+1) germs to C^n germs. -/
theorem regular (hP : P.Regular ⊤)
    {n : ℕ∞} {u : X → V} (hu : P.SmoothSectionAt (n+1) u x) :
    Q.SmoothSectionAt n (D u) x := by
  apply va_slice (u := fun _ => D u) _ (mem_univ (0:ℝ))
  exact h.family.regular hP (mem_univ _) (u := fun _ => u) (hu.pull_smoothWithin smoothWithin_snd)

end FirstOrder

/-! ### Zero symbol -/

/-- Fiber map realizing an operator of zero symbol. -/
def pointMap (P : VectorBundle X V) (D : (X → V) → X → W) (x : X) : V →L[ℝ] W :=
  opMap D (fun y => (P.frame x y).toContinuousLinearMap) x ∘L
    (P.frame x x).symm.toContinuousLinearMap

theorem FirstOrder.pointMap_apply {D σ} (h : FirstOrder P Q D σ)
    (hσ : σ x = 0) {u : X → V} (hu : P.SmoothSectionAt 1 u x) :
    pointMap P D x (u x) = D u x := by
  let e (y : X) := (P.frame x y).toContinuousLinearMap
  let w (y : X) := (P.frame x y).symm (u y)
  have he : ((1 : VectorBundle X V).hom P).SmoothSectionAt 1 e x := Bundle.smoothFrameAt_frame.smoothBundleMapAt.smoothSectionAt
  have hw : SmoothAt 1 w x := hu.smoothAt
  have eq : (fun y => e y (w y)) = u :=
    funext fun y => (P.frame x y).apply_symm_apply _
  have heq := h.leibniz_clm he hw
  rw [eq, hσ, symbolLift_zero, _root_.zero_apply, add_zero] at heq
  exact heq.symm

theorem FirstOrderFamilyOn.pointMap_smooth {D σ} (h : FirstOrderFamilyOn P Q D σ s)
    (hP : P.Regular ⊤) (hσ : ∀ t ∈ s, σ t = 0) :
    ((P.pull Prod.snd).hom (Q.pull Prod.snd)).SmoothSectionOn ⊤
      (fun z => pointMap P (D z.1) z.2) (s ×ˢ univ) := by
  rintro ⟨t,x⟩ ⟨ht,-⟩
  apply Bundle.smoothSectionWithin_hom_iff.mpr
  intro v
  have he : P.SmoothSectionAt ⊤ (fun y => P.frame x y v) x := Bundle.smoothFrameAt_frame.cle_apply smoothAt_const
  refine (h.smooth ht he).congr_of_eventuallyEq_of_mem (Filter.EventuallyEq.symm ?_) ⟨ht, mem_univ _⟩
  have hsnd : Tendsto Prod.snd (𝓝[s ×ˢ univ] (t,x)) (𝓝 x) :=
    continuous_snd.continuousWithinAt
  filter_upwards [self_mem_nhdsWithin, hsnd.eventually (he.eventually (hP _))] with z hz hy
  exact ((h.op hz.1).pointMap_apply (congrFun (hσ _ hz.1) z.2) (hy.of_le le_top)).symm

theorem FirstOrder.pointMap_smooth {D σ} (h : FirstOrder P Q D σ)
    (hP : P.Regular ⊤) (hσ : σ = 0) :
    (P.hom Q).SmoothSection ⊤ (pointMap P D) := by
  apply vsm_slice (u := fun _ => pointMap P D) _ (mem_univ (0:ℝ))
  rw [← Bundle.hom_pull]
  exact h.family.pointMap_smooth hP (fun _ _ => hσ)

/-! ### Example -/

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
/-- The differential on vector-valued functions is a first-order operator. -/
theorem firstOrder_diff :
    FirstOrder (1 : VectorBundle X V) ((tangentBundle X).hom 1) diff (fun _ ξ v => ξ.smulRight v) where
  smooth {x u} hu := by
    have h := (Bundle.smoothSectionAt_one.mp hu).smoothSectionAt_diff (le_top (a := (⊤ : ℕ∞) + 1))
    rw [tangentBundle_self, Bundle.pull_one] at h
    exact h
  add hu hv := by
    apply diffWithin_eq (uniqueDiffOnLeaves_univ.uniqueDiffWithinLeaf (mem_univ _))
    exact (Bundle.smoothSectionAt_one.mp hu).hasFDerivWithinAt_inChart.add
      (Bundle.smoothSectionAt_one.mp hv).hasFDerivWithinAt_inChart
  leibniz hf hu := by
    apply diffWithin_eq (uniqueDiffOnLeaves_univ.uniqueDiffWithinLeaf (mem_univ _))
    have h := hf.hasFDerivWithinAt_inChart.smul (Bundle.smoothSectionAt_one.mp hu).hasFDerivWithinAt_inChart
    simp only [Function.comp_apply, inverseCoord_coord_self] at h
    exact h

end Yamabe.Elliptic

end

end

end OAI
