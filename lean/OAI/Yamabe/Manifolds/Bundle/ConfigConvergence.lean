module

public import OAI.Yamabe.Manifolds.Bundle.SmoothConvergence
public import OAI.Yamabe.Monopole.Pullback
import OAI.Yamabe.Manifolds.Bundle.LeafwiseConfigs
import OAI.Yamabe.Manifolds.Bundle.Basic
import OAI.Yamabe.Manifolds.ProductModel
import OAI.Yamabe.Manifolds.Bundle.SmoothConfigs
import OAI.Yamabe.Monopole.ConfigurationPullback
import OAI.Yamabe.Manifolds.Bundle.ConvergentFamilies
import OAI.Yamabe.Manifolds.Bundle.UniformLimits
import OAI.Yamabe.Manifolds.Bundle.FilterFamilies

namespace OAI

/-!
# Basic lemmas on smooth convergence of configurations
-/

public section

set_option autoImplicit false

namespace Yamabe.Manifolds.Bundle

open ConfigConvergence

open Monopole Filter Set Topology

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [RegularModel X ⊤]

variable {I : Type} {l : Filter I} {n m : ℕ∞}
variable {B C : Bundle X SpinGaugeGroup} {s t : Set X} {x : X}
variable {z z' : I → Configuration X} {z₀ z₀' : Configuration X}
variable {g g' : I → X → SpinGaugeGroup} {g₀ g₀' : X → SpinGaugeGroup}

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
private theorem filterLimit_uniqueDiffOnLeaves (l : Filter I) (hs : UniqueDiffOnLeaves s) :
    UniqueDiffOnLeaves ((Prod.snd : FilterLimit l × X → X) ⁻¹' s) :=
  uniqueDiffOnLeaves_param.mpr fun _ => hs

private theorem filterLimit_regular (l : Filter I) (h : B.RegularOn n s) :
    (B.pull (Prod.snd : FilterLimit l × X → X)).RegularOn n (Prod.snd ⁻¹' s) :=
  h.pull smoothOn_snd (fun _ => id)

/-! ### Configurations -/

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
theorem ConfigConvergesOn.of_le (h : B.ConfigConvergesOn l n z z₀ s) (hm : m ≤ n) :
    B.ConfigConvergesOn l m z z₀ s :=
  fun x hx => (h x hx).of_le hm

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
theorem ConfigConvergesOn.congr (h : B.ConfigConvergesOn l n z z₀ s)
    (he : ∀ᶠ i in l, EqOn (z' i) (z i) s) (he₀ : EqOn z₀' z₀ s) :
    B.ConfigConvergesOn l n z' z₀' s :=
  fun x hx => (h x hx).congr_of_eventuallyEq hx (extend_congrWithin he he₀ x)

omit [FiniteDimensional ℝ E] in
theorem ConfigConvergesOn.mono (h : B.ConfigConvergesOn l n z z₀ s)
    (hB : B.RegularOn ⊤ s) (hs : UniqueDiffOnLeaves s) (ht : UniqueDiffOnLeaves t) (hts : t ⊆ s) :
    B.ConfigConvergesOn l n z z₀ t :=
  fun x hx => (h x (hts hx)).mono hx (filterLimit_uniqueDiffOnLeaves l ht) (filterLimit_uniqueDiffOnLeaves l hs)
    (preimage_mono hts) ((filterLimit_regular l hB _ (hts hx)).of_le le_top)

omit [FiniteDimensional ℝ E] in
theorem ConfigConvergesOn.smoothConfigAt (h : B.ConfigConvergesOn l n z z₀ s)
    (hs : IsOpen s) (hx : x ∈ s) :
    (B.pull (Prod.snd : FilterLimit l × X → X)).SmoothConfigAt n (FilterLimit.extend₂ z z₀) (.limitPoint, x) :=
  (smoothConfigWithin_iff_smoothConfigAt ((hs.preimage continuous_snd).mem_nhds hx)).mp (h x hx)

omit [FiniteDimensional ℝ E] in
theorem ConfigConvergesOn.of_smoothConfigAt (hs : IsOpen s)
    (h : ∀ x ∈ s, (B.pull (Prod.snd : FilterLimit l × X → X)).SmoothConfigAt n
      (FilterLimit.extend₂ z z₀) (.limitPoint, x)) :
    B.ConfigConvergesOn l n z z₀ s :=
  fun x hx => (smoothConfigWithin_iff_smoothConfigAt ((hs.preimage continuous_snd).mem_nhds hx)).mpr (h x hx)

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
theorem ConfigConvergesOn.limit (h : B.ConfigConvergesOn l n z z₀ s)
    (_hB : B.RegularOn ⊤ s) (_hs : UniqueDiffOnLeaves s) : B.SmoothConfigOn n z₀ s :=
  fun _x hx => (h.configFamilyWithin hx).smoothConfigWithin

omit [FiniteDimensional ℝ E] in
theorem ConfigConvergesOn.eventually (h : B.ConfigConvergesOn l n z z₀ s)
    (hB : B.RegularOn ⊤ s) (hs : UniqueDiffOnLeaves s) (hsc : IsCompact s) :
    ∀ᶠ i in l, B.SmoothConfigOn n (z i) s := by
  have hev : ∀ᶠ i in l, ∀ x ∈ s,
      (B.pull (Prod.snd : FilterLimit l × X → X)).SmoothConfigWithin n (FilterLimit.extend₂ z z₀)
      (Prod.snd ⁻¹' s) (.at i,x) :=
    uniformWithin hsc (fun x hx => (h x hx).eventually (filterLimit_uniqueDiffOnLeaves l hs)
      ((filterLimit_regular l hB _ hx).of_le le_top))
  filter_upwards [hev] with i hi
  intro x hx
  have hf : B.ConfigFamilyWithin n (FilterLimit.extend z z₀) s (.at i : FilterLimit l) x :=
    configFamilyWithin_param_iff_smoothConfigWithin.mpr (hi x hx)
  exact without_expected_type hf.smoothConfigWithin

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
theorem ConfigConvergesOn.tendsto (h : B.ConfigConvergesOn l n z z₀ s)
    (_hB : B.RegularOn ⊤ s) (_hs : UniqueDiffOnLeaves s) (hx : x ∈ s) :
    Tendsto (fun i => z i x) l (𝓝 (z₀ x)) :=
  without_expected_type FilterLimit.continuousAt_limitPoint.mp ((h.configFamilyWithin hx).smoothAt hx).continuousAt

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
theorem ConfigConvergesOn.const (_hB : B.RegularOn ⊤ s) (_hs : UniqueDiffOnLeaves s)
    (hz : B.SmoothConfigOn n z₀ s) : B.ConfigConvergesOn l n (fun _ => z₀) z₀ s := by
  apply Bundle.configConvergesOn_iff_configFamilyWithin.mpr
  rw [show FilterLimit.extend (l := l) (fun _ => z₀) z₀ = (fun _ => z₀) by funext p; cases p <;> rfl]
  exact fun x hx => (hz x hx).configFamilyWithin

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
theorem ConfigConvergesOn.reindex {J : Type} {l' : Filter J} {f : J → I}
    (h : B.ConfigConvergesOn l n z z₀ s)
    (_hB : B.RegularOn ⊤ s) (_hs : UniqueDiffOnLeaves s) (hf : Tendsto f l' l) :
    B.ConfigConvergesOn l' n (z ∘ f) z₀ s := by
  let r : FilterLimit l' → FilterLimit l := FilterLimit.extend (FilterLimit.at ∘ f) FilterLimit.limitPoint
  have hr : Smooth n r :=
    smooth_reparam_iff.mpr (FilterLimit.continuous_extend.mpr (FilterLimit.tendsto_at.comp hf))
  apply Bundle.configConvergesOn_iff_configFamilyWithin.mpr
  rw [show FilterLimit.extend (l := l') (z ∘ f) z₀ = FilterLimit.extend z z₀ ∘ r by
    funext p; cases p <;> rfl]
  exact fun x hx => (h.configFamilyWithin hx).comp (hr _)

omit [FiniteDimensional ℝ E] in
theorem ConfigConverges.limit (h : B.ConfigConverges l n z z₀)
    (hB : B.Regular ⊤) : B.SmoothConfig n z₀ :=
  fun x => ConfigConvergesOn.limit h hB.regularOn uniqueDiffOnLeaves_univ x trivial

omit [FiniteDimensional ℝ E] in
theorem ConfigConverges.exists_extension [CompactSpace X] (h : B.ConfigConverges l n z z₀)
    (hB : B.Regular ⊤) :
    ∃ z', (B.pull (Prod.snd : FilterLimit l × X → X)).SmoothConfig n (FilterLimit.extend₂ z' z₀) ∧
      z' =ᶠ[l] z := by
  let P := (B.pull (Prod.snd : FilterLimit l × X → X)).SmoothConfigAt n (FilterLimit.extend₂ z z₀)
  have ev (x) : ∀ᶠ p in 𝓝 (FilterLimit.limitPoint, x), P p :=
    (ConfigConvergesOn.smoothConfigAt h isOpen_univ (mem_univ x)).eventually
      (((hB.pull smooth_snd) _).of_le le_top)
  have hP : ∀ᶠ p in 𝓝 FilterLimit.limitPoint, ∀ x, P (p,x) := by
    simpa only [mem_univ, forall_true_left] using
      (isCompact_univ.eventually_forall_of_forall_eventually
        (P := fun p x => P (p,x)) fun x _ => ev x)
  obtain ⟨r, hr, hpr, hr₀, hre⟩ := exists_collapse hP
  let z' := FilterLimit.extend z z₀ ∘ r ∘ FilterLimit.at
  refine ⟨z', ?_, hre.mono fun i hi => congrArg (FilterLimit.extend z z₀) hi⟩
  rintro ⟨p,x⟩
  suffices B.ConfigFamilyAt n (FilterLimit.extend z' z₀) p x from
    without_expected_type configFamilyAt_param_iff_smoothConfigAt.mp this
  rw [show FilterLimit.extend (l := l) z' z₀ = FilterLimit.extend z z₀ ∘ r by
    funext p
    cases p
    · change _ = FilterLimit.extend z z₀ (r FilterLimit.Base.limitPoint)
      rw [hr₀]; rfl
    · rfl]
  have hf : B.ConfigFamilyAt n (FilterLimit.extend z z₀) (r p) x :=
    configFamilyAt_param_iff_smoothConfigAt.mpr (hpr p x)
  exact hf.comp (smooth_reparam_iff.mpr hr _)

/-! ### Bundle isomorphisms -/

theorem MapConvergesOn.of_le (h : B.MapConvergesOn C l n g g₀ s) (hm : m ≤ n) :
    B.MapConvergesOn C l m g g₀ s :=
  fun x hx => (h x hx).of_le hm

theorem MapConvergesOn.congr (h : B.MapConvergesOn C l n g g₀ s)
    (he : ∀ᶠ i in l, EqOn (g' i) (g i) s) (he₀ : EqOn g₀' g₀ s) :
    B.MapConvergesOn C l n g' g₀' s :=
  fun x hx => (h x hx).congr_of_eventuallyEq_of_mem (extend_congrWithin he he₀ x) hx

theorem MapConvergesOn.mono (h : B.MapConvergesOn C l n g g₀ s) (hts : t ⊆ s) :
    B.MapConvergesOn C l n g g₀ t :=
  fun x hx => (h x (hts hx)).mono (preimage_mono hts)

theorem MapConvergesOn.limit (h : B.MapConvergesOn C l n g g₀ s) : B.SmoothBundleMapOn C n g₀ s := by
  intro x hx
  have hi : SmoothWithin n (fun y => ((.limitPoint : FilterLimit l), y)) s x := smoothWithin_const.prodMk smoothWithin_id
  exact without_expected_type (h x hx).pull_of_eq hi (fun _ => id) rfl

theorem MapConvergesOn.tendsto (h : B.MapConvergesOn C l n g g₀ s) (hx : x ∈ s) :
    Tendsto (fun i => g i x) l (𝓝 (g₀ x)) :=
  smoothBundleMapWithin_tendsto (h x hx) hx

theorem MapConvergesOn.const (hg : B.SmoothBundleMapOn C n g₀ s) :
    B.MapConvergesOn C l n (fun _ => g₀) g₀ s := by
  intro x hx
  have hi : SmoothWithin n Prod.snd (Prod.snd ⁻¹' s) ((.limitPoint : FilterLimit l), x) := smoothWithin_snd
  refine ((hg x hx).pull_of_eq hi (fun _ => id) rfl).congr_of_mem ?_ hx
  rintro ⟨p,y⟩ _
  cases p <;> rfl

theorem MapConvergesOn.inv (h : B.MapConvergesOn C l n g g₀ s) :
    C.MapConvergesOn B l n g⁻¹ g₀⁻¹ s := by
  intro x hx
  refine (h x hx).inv.congr_of_mem ?_ hx
  rintro ⟨p,y⟩ _
  cases p <;> rfl

theorem MapConvergesOn.mul {D : Bundle X SpinGaugeGroup}
    (h' : C.MapConvergesOn D l n g' g₀' s) (h : B.MapConvergesOn C l n g g₀ s) :
    B.MapConvergesOn D l n (g' * g) (g₀' * g₀) s := by
  intro x hx
  refine ((h' x hx).mul (h x hx)).congr_of_mem ?_ hx
  rintro ⟨p,y⟩ _
  cases p <;> rfl

/-! ### Gauge action -/

omit [FiniteDimensional ℝ E] in
theorem ConfigConvergesOn.actWithin (h : B.ConfigConvergesOn l n z z₀ s)
    (hB : B.RegularOn ⊤ s) (hC : C.RegularOn ⊤ s) (hs : UniqueDiffOnLeaves s)
    (hg : B.MapConvergesOn C l (n+1) g g₀ s) :
    C.ConfigConvergesOn l n (fun i => B.actWithin C (g i) (z i) s) (B.actWithin C g₀ z₀ s) s := by
  intro x hx
  rw [extend_actWithin]
  exact (h x hx).actWithin hx (filterLimit_uniqueDiffOnLeaves l hs)
    ((filterLimit_regular l hB _ hx).of_le le_top)
    ((filterLimit_regular l hC _ hx).of_le le_top) (hg x hx)

omit [FiniteDimensional ℝ E] in
theorem ConfigConvergesOn.act (h : B.ConfigConvergesOn l n z z₀ s)
    (hB : B.RegularOn ⊤ s) (hC : C.RegularOn ⊤ s) (hs : IsOpen s)
    (hg : B.MapConvergesOn C l (n+1) g g₀ s) :
    C.ConfigConvergesOn l n (fun i => B.act C (g i) (z i)) (B.act C g₀ z₀) s := by
  have he (u : X → SpinGaugeGroup) (w : Configuration X) :
      EqOn (B.act C u w) (B.actWithin C u w s) s :=
    fun _ hx => (actWithin_of_mem (hs.mem_nhds hx)).symm
  exact ConfigConvergesOn.congr (ConfigConvergesOn.actWithin h hB hC (uniqueDiffOnLeaves_of_isOpen hs) hg)
    (.of_forall fun _ => he _ _) (he _ _)

omit [FiniteDimensional ℝ E] in
theorem ConfigConverges.act (h : B.ConfigConverges l n z z₀)
    (hB : B.Regular ⊤) (hC : C.Regular ⊤)
    (hg : B.MapConvergesOn C l (n+1) g g₀ univ) :
    C.ConfigConverges l n (fun i => B.act C (g i) (z i)) (B.act C g₀ z₀) :=
  ConfigConvergesOn.act h hB.regularOn hC.regularOn isOpen_univ hg

/-! ### Fixed pullback -/

variable {Y F : Type} [TopologicalSpace Y] [Space Y] [Model Y F]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [RegularModel Y ⊤]

variable {u : Set Y} {f : Y → X}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem ConfigConvergesOn.pullWithin (h : B.ConfigConvergesOn l n z z₀ s)
    (hB : B.RegularOn ⊤ s) (hs : UniqueDiffOnLeaves s) (hu : UniqueDiffOnLeaves u)
    (hf : SmoothOn ⊤ f u) (hm : MapsTo f u s) :
    (B.pull f).ConfigConvergesOn l n
      (fun i => Configuration.pullW f (z i) u) (Configuration.pullW f z₀ u) u := by
  intro x hx
  rw [extend_pullWithin]
  have hfp : SmoothOn ⊤ (Prod.map (id : FilterLimit l → FilterLimit l) f) (Prod.snd ⁻¹' u) :=
    smoothOn_fst.prodMk (hf.comp smoothOn_snd (fun _ => id))
  exact without_expected_type
    SmoothConfigWithin.pullWithin (x := ((.limitPoint : FilterLimit l), x)) (f := Prod.map id f)
      (h (f x) (hm hx)) hx (filterLimit_uniqueDiffOnLeaves l hu) (filterLimit_uniqueDiffOnLeaves l hs)
      ((hfp _ hx).of_le le_top) (fun _ hh => hm hh)
      ((filterLimit_regular l hB _ (hm hx)).of_le le_top)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem ConfigConvergesOn.pull (h : B.ConfigConvergesOn l n z z₀ s)
    (hB : B.RegularOn ⊤ s) (hs : UniqueDiffOnLeaves s) (hu : IsOpen u)
    (hf : SmoothOn ⊤ f u) (hm : MapsTo f u s) :
    (B.pull f).ConfigConvergesOn l n
      (fun i => Configuration.pull f (z i)) (Configuration.pull f z₀) u := by
  have he (w : Configuration X) : EqOn (Configuration.pull f w) (Configuration.pullW f w u) u :=
    fun _ hx => (Configuration.pullW_of_mem (hu.mem_nhds hx) w).symm
  exact ConfigConvergesOn.congr (ConfigConvergesOn.pullWithin h hB hs (uniqueDiffOnLeaves_of_isOpen hu) hf hm)
    (.of_forall fun _ => he _) (he _)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem ConfigConverges.pull (h : B.ConfigConverges l n z z₀)
    (hB : B.Regular ⊤) (hf : Smooth ⊤ f) :
    (B.pull f).ConfigConverges l n (fun i => Configuration.pull f (z i)) (Configuration.pull f z₀) :=
  ConfigConvergesOn.pull h hB.regularOn uniqueDiffOnLeaves_univ isOpen_univ hf.smoothOn (mapsTo_univ _ _)

end Yamabe.Manifolds.Bundle

end
end OAI
