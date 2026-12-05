module

public import OAI.Yamabe.Manifolds.Space.Basic
public import OAI.Yamabe.Manifolds.Model

namespace OAI

/-!
# Further utilities: parameter domains
-/

public section

open Set Filter Topology

namespace Yamabe.Manifolds

open Space

universe u v

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
  [Space X] [Space Y]
variable {n m : ℕ∞} {f f' : X → Y} {s t : Set X} {x : X}

/-- Good target for parameters. Equivalently, each `emb x` is continuous on a
neighborhood of its center (the bare `Space` only requires continuity at it).

Towards such a target, continuous maps from `Param P` are automatically smooth.
For instance, `Param P → X` smoothness follows just from continuity, so
smoothness results for families on `X` can be applied to continuous paths in it. -/
class ParamTarget (X : Type*) [outParam (TopologicalSpace X)] [outParam (Space X)] : Prop where
  smooth : Smooth ⊤ (Param.val : Param X → X)

/-- Parameter-like source (also for products of parameters).
Towards a `ParamTarget`, continuous maps are automatically smooth. -/
class ParamSource (X : Type*) [outParam (TopologicalSpace X)] [outParam (Space X)] : Prop where
  smooth : Smooth ⊤ (Param.mk : X → Param X)

variable {P : Type*} [TopologicalSpace P]

instance : ParamTarget (Param P) := ⟨smooth_reparam_iff.mpr Param.continuous_val⟩
instance : ParamSource (Param P) := ⟨smooth_reparam_iff.mpr Param.continuous_mk⟩

theorem smooth_param_val [ParamTarget X] : Smooth n (Param.val : Param X → X) :=
  ParamTarget.smooth.of_le le_top

theorem smooth_param_mk [ParamSource X] : Smooth n (Param.mk : X → Param X) :=
  ParamSource.smooth.of_le le_top

@[jet] theorem SmoothWithin.param_val [ParamTarget Y] {f : X → Param Y}
    (h : SmoothWithin n f s x) : SmoothWithin n (fun x ↦ (f x).val) s x :=
  smooth_param_val.comp_smoothWithin h

@[jet low] theorem SmoothWithin.param_mk [ParamSource Y]
    (h : SmoothWithin n f s x) : SmoothWithin n (fun x ↦ Param.mk (f x)) s x :=
  smooth_param_mk.comp_smoothWithin h

theorem smoothAt_from_param [ParamSource X] [ParamTarget Y]
    (hf : ∀ᶠ y in 𝓝 x, ContinuousAt f y) : SmoothAt n f x := by
  have hg : SmoothAt n (X := Param X) (Y := Param Y) f (Param.mk x) :=
    smoothAt_reparam (P := X) (Q := Y) hf
  exact smooth_param_val.comp_smoothAt (hg.comp smooth_param_mk.smoothAt)

theorem smooth_from_param [ParamSource X] [ParamTarget Y] (hf : Continuous f) : Smooth n f :=
  fun _ ↦ smoothAt_from_param (.of_forall fun _ ↦ hf.continuousAt)

theorem SmoothWithin.of_parametric [ParamTarget Y] {g : parameters X → Y}
    (hc : ∀ᶠ p in 𝓝 (parameter x), ContinuousAt g p)
    (he : ∀ᶠ y in 𝓝[insert x s] x, g (parameter y) = f y) : SmoothWithin n f s x := by
  have : SmoothWithin n (fun x ↦ Param.mk (f x)) s x :=
    smoothWithin_into_param_iff.mpr ⟨g, hc, he⟩
  exact this.param_val

private theorem of_val (h : Smooth n (Param.val : Param X → X)) (x : X) :
    ∀ᶠ y in 𝓝 x, ContinuousAt (embedding x) y := by
  obtain ⟨g, hg, he⟩ := h.fits (x := Param.mk x) |>.chart 0 (by simp)
  have hc : ∀ᶠ y in 𝓝 x, ContinuousAt (fun p : X ↦ g p .unit) y := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually hg.eventually]
      with _ hy using hy.continuousAt.comp_of_eq (continuousAt_id.prodMk continuousAt_const) rfl
  rw [nhdsWithin_univ] at he
  change ∀ᶠ y in 𝓝 x, g y .unit = embedding x y at he
  filter_upwards [hc, eventually_eventually_nhds.mpr he]
    with _ hc' he' using hc'.congr he'

theorem paramTarget_iff : ParamTarget X ↔
    ∀ x : X, ∀ᶠ y in 𝓝 x, ContinuousAt (embedding x) y := by
  refine ⟨fun h ↦ of_val h.smooth, fun h ↦ ?_⟩
  constructor
  rw [smooth_iff_fits]
  intro x
  exact ⟨Param.continuous_val.continuousWithinAt,
    ⟨(parameter : X → parameters X), .of_forall fun _ ↦ (continuous_parameter (X := X)).continuousAt, .of_forall fun _ ↦ rfl⟩,
    fun _ _ ↦ ⟨fun p _ ↦ embedding x.val p, Parametric.param (h x.val), .of_forall fun _ ↦ rfl⟩⟩

theorem paramTarget_of_smooth_val (h : Smooth n (Param.val : Param X → X)) : ParamTarget X :=
  paramTarget_iff.mpr (of_val h)

instance (priority := 100) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ParamTarget E :=
  paramTarget_iff.mpr fun _ ↦ .of_forall fun _ ↦ continuousAt_id

instance [ParamTarget X] [ParamTarget Y] : ParamTarget (X × Y) where
  smooth :=
    (smooth_from_param (continuous_fst.comp Param.continuous_val)).prodMk
      (smooth_from_param (continuous_snd.comp Param.continuous_val))

theorem paramTarget_induced {W : Type u} [TopologicalSpace W] [ParamTarget X]
    {i : W → X} (hi : Continuous i) :
    letI := Space.induced i hi
    ParamTarget W := by
  let := Space.induced i hi
  have h := paramTarget_iff.mp ‹ParamTarget X›
  rw [paramTarget_iff]
  intro x
  filter_upwards [hi.continuousAt.eventually (h (i x))]
    with _ hy using hy.comp hi.continuousAt

instance (priority := 10) [ParamTarget X] {p : X → Prop} : ParamTarget (Subtype p) :=
  paramTarget_induced continuous_subtype_val

theorem paramSource_iff : ParamSource X ↔
    ∀ x : X, ∃ p : parameters X → X, (∀ᶠ y in 𝓝 (parameter x), ContinuousAt p y) ∧
      ∀ᶠ y in 𝓝 x, p (parameter y) = y := by
  have hi : ParamSource X ↔ Smooth ⊤ (Param.mk : X → Param X) :=
    ⟨fun h ↦ h.smooth, ParamSource.mk⟩
  rw [hi, Smooth]
  refine forall_congr' fun x ↦ ?_
  rw [SmoothAt, smoothWithin_into_param_iff, insert_eq_of_mem (mem_univ ..), nhdsWithin_univ]
  rfl

instance [hx : ParamSource X] [hy : ParamSource Y] : ParamSource (X × Y) := by
  rw [paramSource_iff]
  intro z
  obtain ⟨p, hp, hpe⟩ := paramSource_iff.mp hx z.1
  obtain ⟨q, hq, hqe⟩ := paramSource_iff.mp hy z.2
  refine ⟨fun w ↦ (p w.1, q w.2), ?_, ?_⟩
  · filter_upwards [(@continuousAt_fst _ _ _ _ (parameter z)).eventually hp,
      (@continuousAt_snd _ _ _ _ (parameter z)).eventually hq]
      with _ hp' hq' using (hp'.comp continuousAt_fst).prodMk (hq'.comp continuousAt_snd)
  · filter_upwards [continuousAt_fst.eventually hpe, continuousAt_snd.eventually hqe]
      with _ hp' hq' using Prod.ext hp' hq'

section Pi
variable {ι : Type*} [Fintype ι] {Z : ι → Type*}
  [∀ i, TopologicalSpace (Z i)] [∀ i, Space (Z i)]

instance [∀ i, ParamTarget (Z i)] : ParamTarget (∀ i, Z i) where
  smooth := smooth_pi.mpr fun i ↦ smooth_from_param ((continuous_apply i).comp Param.continuous_val)

instance [hz : ∀ i, ParamSource (Z i)] : ParamSource (∀ i, Z i) := by
  rw [paramSource_iff]
  intro z
  choose p hp hpe using fun i ↦ paramSource_iff.mp (hz i) (z i)
  refine ⟨fun w i ↦ p i (w i), ?_, ?_⟩
  · have h (i : ι) : ∀ᶠ w in 𝓝 (parameter z), ContinuousAt (fun v : parameters (∀ i, Z i) ↦ p i (v i)) w :=
      ((continuous_apply i).continuousAt.eventually (hp i)).mono fun _ h ↦
        h.comp_of_eq (continuous_apply i).continuousAt rfl
    filter_upwards [eventually_all.mpr h] with _ h' using continuousAt_pi.mpr h'
  · have h (i : ι) : ∀ᶠ w in 𝓝 z, p i (parameter (w i)) = w i :=
      (continuous_apply i).continuousAt.eventually (hpe i)
    filter_upwards [eventually_all.mpr h] with _ h' using funext h'

end Pi

end Yamabe.Manifolds

namespace Yamabe.Manifolds

variable {X E : Type*} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A regular manifold is a good target for parameters. Thus, for instance,
a smooth family on the manifold gives a continuous family along any path.
Applies even in infinite dimension or with corners. -/
theorem paramTarget_of_reg (n : ℕ∞) [r : RegularModel X n] : ParamTarget X := by
  apply paramTarget_of_smooth_val (n := n)
  intro q
  let x := q.val
  have hsrc := (r.isOpen x).mem_nhds (r.mem x)
  have he : ∀ᶠ p in 𝓝 q, p.val ∈ chartSource x := hsrc
  have hc : SmoothAt n (fun p : Param X ↦ fullChart x p.val) q := by
    apply smoothAt_from_param
    filter_upwards [he] with p hp
    exact ((smooth_pos (n := n) (X := X)).continuous.continuousAt.prodMk
      ((r.smoothOn_coord x).smoothAt ((r.isOpen x).mem_nhds hp)).continuousAt).comp
        Param.continuous_val.continuousAt
  have hb := r.smoothOn_chartInverse x (fullChart x q.val) ⟨q.val, r.mem x, rfl⟩
  have hd : SmoothAt n (fun p : Param X ↦ chartInverse x (fullChart x p.val)) q :=
    hb.comp'_of_eq hc
      ((he.filter_mono nhdsWithin_le_nhds).mono fun p hp ↦ ⟨p.val, hp, rfl⟩) rfl
  exact hd.congr_of_eventuallyEq (he.mono fun _ hp ↦ (r.leftInv x hp).symm)

instance (priority := 15) [RegularModel X 0] : ParamTarget X :=
  paramTarget_of_reg 0

end Yamabe.Manifolds

end

end OAI
