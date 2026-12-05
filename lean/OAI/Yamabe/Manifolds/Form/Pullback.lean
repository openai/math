module

public import OAI.Yamabe.Manifolds.Form.Linearity
public import OAI.Yamabe.Manifolds.BundleTangentRegularity
import OAI.Yamabe.Manifolds.SmoothAt.SecondDifferential

namespace OAI

/-!
# Exterior derivative: charts, pullback and d² = 0
-/

public section
noncomputable section

open Filter Topology Set
open scoped Yamabe.NormedInstances

set_option maxSynthPendingDepth 8

namespace Yamabe.Manifolds

variable {X Y E F U V W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace X] [Space X] [Model X E]
  [TopologicalSpace Y] [Space Y] [Model Y F]
  {p q : ℕ} {n : ℕ∞} {s : Set X} {x : X}

open Bundle ContinuousAlternatingMap

section Regular

lemma diffWithin_alt_pull [RegularModel X 1] {f : X → U →L[ℝ] F} {b : X → Alternating F V p}
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hf : SmoothWithin 1 f s x) (hb : SmoothWithin 1 b s x) :
    diffWithin (fun y => Alternating.pull (f y) (b y)) s x =
      Alternating.pullL (f x) ∘L diffWithin b s x +
        (b x).fderivCompContinuousLinearMap (f x) ∘L diffWithin f s x := by
  have hb' : HasFDerivWithinAt (b ∘ inverseCoord x) (diffWithin b s x)
      (leafTargetOn x s) (coord x x) := hb.hasFDerivWithinAt_inChart
  have hf' : HasFDerivWithinAt (f ∘ inverseCoord x) (diffWithin f s x)
      (leafTargetOn x s) (coord x x) := hf.hasFDerivWithinAt_inChart
  have h := hb'.continuousAlternatingMapCompContinuousLinearMap hf'
  simp only [Function.comp_apply, inverseCoord_coord_self] at h
  exact diffWithin_eq (hs.uniqueDiffWithinLeaf hx) h

private abbrev derivativeInFrame (f : X → F) (s : Set X) (x y : X) : E →L[ℝ] F :=
  diffWithin f s y ∘L ((tangentBundle X).frame x y).toContinuousLinearMap

private lemma smoothWithin_derivativeInFrame {m : ℕ∞} [RegularModel X m] (hm : n+1 ≤ m)
    {f : X → F} (hf : SmoothWithin m f s x) (hx : x ∈ s)
    (hs : UniqueDiffOnLeaves s) : SmoothWithin n (derivativeInFrame f s x) s x := by
  have h := hf.smoothSectionWithin_diffWithin hm hx hs
  rw [tangentBundle_self] at h
  exact h

private lemma derivativeInFrame_symm [RegularModel X 2] {f : X → F} (hf : SmoothWithin 2 f s x)
    (hx : x ∈ s)
    (hs : UniqueDiffOnLeaves s) (u v : E) :
    diffWithin (derivativeInFrame f s x) s x u v = diffWithin (derivativeInFrame f s x) s x v u := by
  have h := hf.isSymmDiffWithin hx hs u v
  rw [tangentBundle_self] at h
  exact h

lemma Form.toContinuousMap_self [RegularModel X 0] (α : Form X V p) (x : X) :
    α.toContinuousMap x x = α x := by
  rw [toContinuousMap, tangentBundle_frame_self]; rfl

lemma Form.pull_coord [RegularModel X 1] (α : Form X V p) {y : X} (hy : y ∈ chartSource x) :
    Alternating.pull (diff (coord x) y) (α.toContinuousMap x y) = α y := by
  rw [toContinuousMap, tangentBundle_frame hy, ← coe_coordDiff hy]
  ext v
  simp

lemma Bundle.RegularWithin.forms [RegularModel X (n+1)] {P : VectorBundle X V}
    (hP : P.RegularWithin n s x) (p : ℕ) :
    (P.forms p).RegularWithin n s x :=
  (regular_tangentBundle X).regularWithin.alternatingTensors hP p

lemma Bundle.Regular.forms [RegularModel X (n+1)] {P : VectorBundle X V}
    (hP : P.Regular n) (p : ℕ) :
    (P.forms p).Regular n :=
  fun x => RegularWithin.forms (hP x) p

lemma Bundle.regular_forms [RegularModel X (n+1)] (p : ℕ) :
    ((1 : VectorBundle X V).forms p).Regular n :=
  regular_one.forms p

variable [RegularModel X 2]

/-- Differentiate a sum of pullbacks of coordinate forms, encoded by a varying
coefficient `β`. Hessian terms cancel under alternation. -/
lemma exteriorDerivativeWithin_alt_pull_diffWithin (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    {f : X → F} {β : X → Alternating F V p} (hf : SmoothWithin 2 f s x) (hβ : SmoothWithin 1 β s x) :
    exteriorDerivativeWithin (fun y => Alternating.pull (diffWithin f s y) (β y)) s x =
      .alternatizeUncurryFin (Alternating.pullL (diffWithin f s x) ∘L diffWithin β s x) := by
  change alternatizeUncurryFin (diffWithin (fun y => Alternating.pull (derivativeInFrame f s x y) (β y)) s x) = _
  have h0 : derivativeInFrame f s x x = diffWithin f s x := by
    rw [derivativeInFrame, tangentBundle_frame_self]
    rfl
  rw [diffWithin_alt_pull hx hs (smoothWithin_derivativeInFrame (n := 1) (m := 2) le_rfl hf hx hs) hβ, h0,
      alternatizeUncurryFin_add,
      alternatizeUncurryFin_fderivCompContinuousLinearMap_eq_zero, add_zero]
  exact derivativeInFrame_symm hf hx hs

variable {α : Form X V p}

/-- Fixed-coordinate formula for the exterior derivative. -/
lemma exteriorDerivativeWithin_coord {y : X} (hy : y ∈ s) (hs : UniqueDiffOnLeaves s)
    (hyx : y ∈ chartSource x)
    (hα : SmoothWithin 1 (fun z => Alternating.pull ((tangentBundle X).frame x z).toContinuousLinearMap (α z)) s y) :
    Alternating.pull ((tangentBundle X).frame x y).toContinuousLinearMap (exteriorDerivativeWithin α s y) =
      .alternatizeUncurryFin
        (diffWithin (fun z => Alternating.pull ((tangentBundle X).frame x z).toContinuousLinearMap (α z)) s y ∘L
          ((tangentBundle X).frame x y).toContinuousLinearMap) := by
  change SmoothWithin 1 (α.toContinuousMap x) s y at hα
  have h : α =ᶠ[𝓝[s] y] fun z => Alternating.pull (diffWithin (coord x) s z) (α.toContinuousMap x z) := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((isOpen_chartSource x).mem_nhds hyx)] with z hz hzx
    rw [diffWithin_eq_diff hz hs (smoothAt_coord hzx), Form.pull_coord α hzx]
  rw [exteriorDerivativeWithin_congr hy h, exteriorDerivativeWithin_alt_pull_diffWithin hy hs (smoothAt_coord hyx).smoothWithin hα,
      diffWithin_eq_diff hy hs (smoothAt_coord hyx), ← Form.au_pull,
      tangentBundle_frame hyx, ← coe_coordDiff hyx]
  congr 1
  ext v w
  simp

private lemma exteriorDerivativeWithin_toContinuousMap_eventually (hs : UniqueDiffOnLeaves s)
    (hα : SmoothWithin 1 (α.toContinuousMap x) s x) :
    Form.toContinuousMap (exteriorDerivativeWithin α s) x =ᶠ[𝓝[s] x] fun y =>
      alternatizeUncurryFinCLM ℝ E V (derivativeInFrame (α.toContinuousMap x) s x y) := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (chartSource_mem x),
    hα.eventually] with y hy hyx hyα
  exact exteriorDerivativeWithin_coord hy hs hyx hyα

@[jet] lemma Bundle.SmoothSectionWithin.exteriorDerivativeWithin [RegularModel X (n+1)] (hα : (forms 1 p).SmoothSectionWithin (n+1) α s x)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) :
    (forms 1 (p+1)).SmoothSectionWithin n (exteriorDerivativeWithin α s) s x := by
  rw [smoothSectionWithin_forms_one_iff] at hα ⊢
  exact ((smoothWithin_derivativeInFrame (n := n) le_rfl hα hx hs).clm (alternatizeUncurryFinCLM ℝ E V)).congr_of_eventuallyEq_of_mem
    (exteriorDerivativeWithin_toContinuousMap_eventually hs (hα.of_le le_add_self)) hx

@[jet] lemma Bundle.SmoothSectionAt.exteriorDerivative [RegularModel X (n+1)] (hα : (forms 1 p).SmoothSectionAt (n+1) α x) :
    (forms 1 (p+1)).SmoothSectionAt n (exteriorDerivative α) x :=
  SmoothSectionWithin.exteriorDerivativeWithin hα (mem_univ _) uniqueDiffOnLeaves_univ

lemma Bundle.SmoothSection.exteriorDerivative [RegularModel X (n+1)]
    (hα : (forms 1 p).SmoothSection (n+1) α) :
    (forms 1 (p+1)).SmoothSection n (exteriorDerivative α) :=
  fun x => (hα x).exteriorDerivative

lemma exteriorDerivativeWithin_exteriorDerivativeWithin (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hα : (forms 1 p).SmoothSectionWithin 2 α s x) :
    exteriorDerivativeWithin (exteriorDerivativeWithin α s) s x = 0 := by
  rw [smoothSectionWithin_forms_one_iff] at hα
  let d := derivativeInFrame (α.toContinuousMap x) s x
  have hd : SmoothWithin 1 d s x := smoothWithin_derivativeInFrame (n := 1) (m := 2) le_rfl hα hx hs
  let L := alternatizeUncurryFinCLM (n := p) ℝ E V
  have h : diffWithin (fun y => L (d y)) s x = L ∘L diffWithin d s x :=
    diffWithin_eq (hs.uniqueDiffWithinLeaf hx)
      (L.hasFDerivAt.comp_hasFDerivWithinAt _ hd.hasFDerivWithinAt_inChart)
  rw [exteriorDerivativeWithin_eq, diffWithin_congr hx (exteriorDerivativeWithin_toContinuousMap_eventually hs (hα.of_le (by decide))), h]
  exact alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_of_symmetric
    (derivativeInFrame_symm hα hx hs)

lemma exteriorDerivative_exteriorDerivative (hα : (forms 1 p).SmoothSectionAt 2 α x) :
    exteriorDerivative (exteriorDerivative α) x = 0 :=
  exteriorDerivativeWithin_exteriorDerivativeWithin (mem_univ _) uniqueDiffOnLeaves_univ hα

lemma exteriorDerivativeWithin_of1_diffWithin (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    {f : X → V} (hf : SmoothWithin 2 f s x) :
    exteriorDerivativeWithin (fun y => Alternating.of1 (diffWithin f s y)) s x = 0 := by
  have h : (forms 1 0).SmoothSectionWithin 2 (fun y => Alternating.of0 (f y)) s x := smoothSectionWithin_alternatingTensors_of0_iff.mpr hf
  rw [← exteriorDerivativeWithin_exteriorDerivativeWithin hx hs h]
  apply exteriorDerivativeWithin_congr hx
  filter_upwards [self_mem_nhdsWithin] with y hy using (exteriorDerivativeWithin_of0 hy hs f).symm

lemma exteriorDerivative_of1_diff {f : X → V} (hf : SmoothAt 2 f x) :
    exteriorDerivative (fun y => Alternating.of1 (diff f y)) x = 0 :=
  exteriorDerivativeWithin_of1_diffWithin (mem_univ _) uniqueDiffOnLeaves_univ hf

end Regular

section Pull

variable {f : X → Y} {P : VectorBundle Y V} {α : Form Y V p} {t : Set Y}

lemma pullFormWithin_def (f : X → Y) (s : Set X) (α : Form Y V p) (x : X) :
    pullFormWithin f s α x = Alternating.pull (diffWithin f s x) (α (f x)) := rfl

lemma pullFormWithin_apply (f : X → Y) (s : Set X) (α : Form Y V p) (x : X) (v : Fin p → E) :
    pullFormWithin f s α x v = α (f x) (fun i => diffWithin f s x (v i)) := rfl

lemma pullFormWithin_id [RegularModel X 1] (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (α : Form X V p) :
    pullFormWithin id s α x = α x := by
  rw [pullFormWithin_def, diffWithin_id hx hs]; rfl

variable {Z G : Type*} [TopologicalSpace Z] [Space Z] [Model Z G]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {g : Y → Z}

lemma pullFormWithin_comp [RegularModel X 1] [RegularModel Y 1] [RegularModel Z 1]
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hg : SmoothWithin 1 g t (f x)) (hf : SmoothWithin 1 f s x) (hm : MapsTo f s t) (α : Form Z V p) :
    pullFormWithin (g ∘ f) s α x = pullFormWithin f s (pullFormWithin g t α) x := by
  rw [pullFormWithin_def, diffWithin_comp hx hs hg hf hm]
  rfl

lemma pullForm_comp [RegularModel X 1] [RegularModel Y 1] [RegularModel Z 1]
    (hg : SmoothAt 1 g (f x)) (hf : SmoothAt 1 f x) (α : Form Z V p) :
    pullForm (g ∘ f) α x = pullForm f (pullForm g α) x :=
  pullFormWithin_comp (mem_univ _) uniqueDiffOnLeaves_univ hg hf (mapsTo_univ _ _) α

section
variable [RegularModel X (n+1)] [RegularModel Y (n+1)]

lemma Bundle.SmoothSectionWithin.pullFormWithin' (hα : (P.forms p).SmoothSectionWithin n α t (f x))
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hf : SmoothWithin (n+1) f s x)
    (hm : ∀ᶠ y in 𝓝[s] x, f y ∈ t) :
    ((P.pull f).forms p).SmoothSectionWithin n (pullFormWithin f s α) s x := by
  have hc : (((tangentBundle Y).pull f).alternatingTensors (P.pull f) p).SmoothSectionWithin n (α ∘ f) s x :=
    hα.pull' (hf.of_le le_self_add) hm
  exact (hf.smoothSectionWithin_diffWithin le_rfl hx hs).alternatingTensors_pull hc

lemma Bundle.SmoothSectionWithin.pullFormWithin (hα : (P.forms p).SmoothSectionWithin n α t (f x))
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hf : SmoothWithin (n+1) f s x) (hm : MapsTo f s t) :
    ((P.pull f).forms p).SmoothSectionWithin n (pullFormWithin f s α) s x :=
  hα.pullFormWithin' hx hs hf (eventually_mem_nhdsWithin.mono hm)

@[jet] lemma Bundle.SmoothSectionAt.pullFormWithin (hα : (P.forms p).SmoothSectionAt n α (f x))
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hf : SmoothWithin (n+1) f s x) :
    ((P.pull f).forms p).SmoothSectionWithin n (pullFormWithin f s α) s x :=
  SmoothSectionWithin.pullFormWithin hα hx hs hf (mapsTo_univ _ _)

@[jet] lemma Bundle.SmoothSectionAt.pullFormWithin_one (hα : (forms 1 p).SmoothSectionAt n α (f x))
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hf : SmoothWithin (n+1) f s x) :
    (forms 1 p).SmoothSectionWithin n (Manifolds.pullFormWithin f s α) s x :=
  hα.pullFormWithin hx hs hf

@[jet] lemma Bundle.SmoothSectionAt.pullForm (hα : (P.forms p).SmoothSectionAt n α (f x)) (hf : SmoothAt (n+1) f x) :
    ((P.pull f).forms p).SmoothSectionAt n (pullForm f α) x := by
  have := reg_zero X (n+1)
  exact hα.pullFormWithin (mem_univ _) uniqueDiffOnLeaves_univ hf

@[jet] lemma Bundle.SmoothSectionAt.pullForm_one (hα : (forms 1 p).SmoothSectionAt n α (f x)) (hf : SmoothAt (n+1) f x) :
    (forms 1 p).SmoothSectionAt n (Manifolds.pullForm f α) x :=
  hα.pullForm hf

lemma Bundle.SmoothSection.pullForm (hα : (P.forms p).SmoothSection n α) (hf : Smooth (n+1) f) :
    ((P.pull f).forms p).SmoothSection n (pullForm f α) :=
  fun x => (hα _).pullForm (hf x)

end

variable [RegularModel X 2] [RegularModel Y 2]

lemma exteriorDerivativeWithin_pullFormWithin' (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hα : (forms 1 p).SmoothSectionWithin 1 α t (f x)) (hf : SmoothWithin 2 f s x)
    (hm : ∀ᶠ y in 𝓝[s] x, f y ∈ t) :
    exteriorDerivativeWithin (pullFormWithin f s α) s x = pullFormWithin f s (exteriorDerivativeWithin α t) x := by
  rw [smoothSectionWithin_forms_one_iff] at hα
  let g := coord (f x)
  have h : pullFormWithin f s α =ᶠ[𝓝[s] x]
      fun y => Alternating.pull (diffWithin (g ∘ f) s y) ((α.toContinuousMap (f x) ∘ f) y) := by
    filter_upwards [self_mem_nhdsWithin,
      hf.continuousWithinAt.eventually (chartSource_mem (f x)), hf.eventually]
      with y hy hyx hyf
    rw [diffWithin_comp_smoothAt hy hs (smoothAt_coord hyx) (hyf.of_le (by decide)),
        Alternating.pull_comp, Function.comp_apply, Form.pull_coord α hyx]
    rfl
  have hf₁ := hf.of_le (show (1 : ℕ∞) ≤ 2 by decide)
  rw [exteriorDerivativeWithin_congr hx h, exteriorDerivativeWithin_alt_pull_diffWithin hx hs ((smoothAt_coord_self _).comp_smoothWithin hf)
      (hα.comp' hf₁ hm), diffWithin_comp_smoothAt hx hs (smoothAt_coord_self _) hf₁,
      diff_coord_self, ContinuousLinearMap.id_comp, diffWithin_comp' hx hs hα hf₁ hm]
  exact Form.au_pull _ _

lemma exteriorDerivativeWithin_pullFormWithin (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hα : (forms 1 p).SmoothSectionWithin 1 α t (f x)) (hf : SmoothWithin 2 f s x) (hm : MapsTo f s t) :
    exteriorDerivativeWithin (pullFormWithin f s α) s x = pullFormWithin f s (exteriorDerivativeWithin α t) x :=
  exteriorDerivativeWithin_pullFormWithin' hx hs hα hf (eventually_mem_nhdsWithin.mono hm)

lemma exteriorDerivativeWithin_pullFormWithin_at (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hα : (forms 1 p).SmoothSectionAt 1 α (f x)) (hf : SmoothWithin 2 f s x) :
    exteriorDerivativeWithin (pullFormWithin f s α) s x = pullFormWithin f s (exteriorDerivative α) x :=
  exteriorDerivativeWithin_pullFormWithin hx hs hα hf (mapsTo_univ _ _)

lemma exteriorDerivative_pullForm (hα : (forms 1 p).SmoothSectionAt 1 α (f x)) (hf : SmoothAt 2 f x) :
    exteriorDerivative (pullForm f α) x = pullForm f (exteriorDerivative α) x :=
  exteriorDerivativeWithin_pullFormWithin_at (mem_univ _) uniqueDiffOnLeaves_univ hα hf

end Pull

end Yamabe.Manifolds

end

end

end OAI
