module

public import OAI.Yamabe.Manifolds.Space.Local
public import OAI.Yamabe.Manifolds.Parametric.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp

namespace OAI

/-!
# Smoothness on spaces

Basic operations: composition, product, subtype, etc.
-/

public section

open Set Filter Topology

namespace Yamabe.Manifolds

open Space

universe u v

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
  [Space X] [Space Y]
variable {n m : ℕ∞} {f : X → Y} {s : Set X} {t : Set Y} {x : X}

variable {Z : Type*} [TopologicalSpace Z] [Space Z] {y : Y}

/-! ## Identity, constant, composition -/

theorem fits_id : Fits n id s x where
  continuous := continuousWithinAt_id
  parameter_map := ⟨id, .of_forall fun _ ↦ continuousAt_id, .of_forall fun _ ↦ rfl⟩
  chart _ _ := ⟨fun _ v ↦ v, Parametric.id, .of_forall fun _ ↦ rfl⟩

theorem smooth_id : Smooth n (id : X → X) := smooth_iff_fits.mpr fun _ ↦ fits_id
theorem smoothOn_id : SmoothOn n id s := smooth_id.smoothOn
theorem smoothAt_id : SmoothAt n id x := smooth_id.smoothAt
theorem smoothWithin_id : SmoothWithin n id s x := smooth_id.smoothWithin

theorem fits_const : Fits n (fun _ ↦ y) s x where
  continuous := continuousWithinAt_const
  parameter_map := ⟨fun _ ↦ parameter y, .of_forall fun _ ↦ continuousAt_const, .of_forall fun _ ↦ rfl⟩
  chart _ _ := ⟨fun _ _ ↦ embedding y y, Parametric.const, .of_forall fun _ ↦ rfl⟩

theorem smooth_const : Smooth n (fun _ : X ↦ y) := smooth_iff_fits.mpr fun _ ↦ fits_const
theorem smoothOn_const : SmoothOn n (fun _ ↦ y) s := smooth_const.smoothOn
theorem smoothAt_const : SmoothAt n (fun _ ↦ y) x := smooth_const.smoothAt
theorem smoothWithin_const : SmoothWithin n (fun _ ↦ y) s x := smooth_const.smoothWithin

section Comp
variable {g : Y → Z}

theorem Space.Fits.comp (hg : Fits n g t (f x)) (hf : Fits n f s x)
    (hst : ∀ᶠ z in 𝓝[s] x, f z ∈ t) (hx : x ∈ s) :
    Fits n (g ∘ f) s x := by
  obtain ⟨p, hp, hpe⟩ := hf.parameter_map
  obtain ⟨q, hq, hqe⟩ := hg.parameter_map
  have hpx := hpe.self_of_nhdsWithin hx
  have hft := tendsto_nhdsWithin_iff.mpr ⟨hf.continuous.tendsto, hst⟩
  refine ⟨hg.continuous.tendsto.comp hft, ?_, ?_⟩
  · refine ⟨q ∘ p, ?_, ?_⟩
    · rw [← hpx] at hq
      filter_upwards [hp.self_of_nhds.eventually hq, hp] with _ hq' hp'
      exact hq'.comp hp'
    · filter_upwards [hpe, hft.eventually hqe] with _ hp' hq'
      exact (congrArg q hp').trans hq'
  · intro k hk
    obtain ⟨a, ha, hae⟩ := hf.chart k hk
    obtain ⟨b, hb, hbe⟩ := hg.chart k hk
    have hb' : Parametric k b (p (parameter x)) (a (parameter x) (embedding x x)) := by
      rw [hpx, hae.self_of_nhdsWithin hx]; exact hb
    refine ⟨fun i z ↦ b (p i) (a i z), (hb'.reparam hp).comp ha, ?_⟩
    filter_upwards [hae, hpe, hft.eventually hbe] with _ ha' hp' hb'
    rw [ha', hp']
    exact hb'

theorem SmoothWithin.comp' (hg : SmoothWithin n g t (f x)) (hf : SmoothWithin n f s x)
    (hst : ∀ᶠ z in 𝓝[s] x, f z ∈ t) : SmoothWithin n (g ∘ f) s x := by
  constructor
  have he : ∀ᶠ z in 𝓝[insert x s] x, f z ∈ insert (f x) t := by
    rw [nhdsWithin_insert, eventually_sup, eventually_pure]
    exact ⟨mem_insert .., hst.mono fun _ ↦ mem_insert_of_mem _⟩
  have ht := tendsto_nhdsWithin_iff.mpr ⟨hf.insert_self.continuousWithinAt.tendsto, he⟩
  filter_upwards [ht.eventually hg.test, hf.test,
    eventually_eventually_nhdsWithin.mpr he, eventually_mem_nhdsWithin]
    with _ hg' hf' he' hz using hg'.comp hf' he' hz

theorem SmoothWithin.comp'_of_eq (hg : SmoothWithin n g t y) (hf : SmoothWithin n f s x)
    (hst : ∀ᶠ z in 𝓝[s] x, f z ∈ t) (heq : f x = y) : SmoothWithin n (g ∘ f) s x := by
  subst y
  exact hg.comp' hf hst

theorem SmoothWithin.comp (hg : SmoothWithin n g t (f x)) (hf : SmoothWithin n f s x)
    (hst : MapsTo f s t) : SmoothWithin n (g ∘ f) s x :=
  hg.comp' hf (eventually_nhdsWithin_of_forall fun _ hz ↦ hst hz)

theorem SmoothWithin.comp_of_eq (hg : SmoothWithin n g t y) (hf : SmoothWithin n f s x)
    (hst : MapsTo f s t) (heq : f x = y) : SmoothWithin n (g ∘ f) s x := by
  subst y
  exact hg.comp hf hst

theorem SmoothWithin.comp_inter (hg : SmoothWithin n g t (f x)) (hf : SmoothWithin n f s x) :
    SmoothWithin n (g ∘ f) (s ∩ f ⁻¹' t) x :=
  hg.comp (hf.mono inter_subset_left) (fun _ hz ↦ hz.2)

theorem SmoothAt.comp_smoothWithin (hg : SmoothAt n g (f x)) (hf : SmoothWithin n f s x) :
    SmoothWithin n (g ∘ f) s x :=
  SmoothWithin.comp hg hf (mapsTo_univ ..)

theorem SmoothAt.comp_smoothWithin_of_eq (hg : SmoothAt n g y) (hf : SmoothWithin n f s x)
    (heq : f x = y) : SmoothWithin n (g ∘ f) s x :=
  SmoothWithin.comp_of_eq hg hf (mapsTo_univ ..) heq

theorem SmoothAt.comp (hg : SmoothAt n g (f x)) (hf : SmoothAt n f x) : SmoothAt n (g ∘ f) x :=
  hg.comp_smoothWithin hf

theorem SmoothAt.comp_of_eq (hg : SmoothAt n g y) (hf : SmoothAt n f x)
    (heq : f x = y) : SmoothAt n (g ∘ f) x :=
  hg.comp_smoothWithin_of_eq hf heq

theorem SmoothOn.comp (hg : SmoothOn n g t) (hf : SmoothOn n f s)
    (hst : MapsTo f s t) : SmoothOn n (g ∘ f) s :=
  fun x hx ↦ (hg _ (hst hx)).comp (hf x hx) hst

theorem SmoothOn.comp_inter (hg : SmoothOn n g t) (hf : SmoothOn n f s) : SmoothOn n (g ∘ f)
    (s ∩ f ⁻¹' t) :=
  hg.comp (hf.mono inter_subset_left) (fun _ hz ↦ hz.2)

theorem Smooth.comp_smoothWithin (hg : Smooth n g) (hf : SmoothWithin n f s x) : SmoothWithin n
    (g ∘ f) s x :=
  hg.smoothAt.comp_smoothWithin hf

theorem Smooth.comp_smoothAt (hg : Smooth n g) (hf : SmoothAt n f x) : SmoothAt n (g ∘ f) x :=
  hg.smoothAt.comp hf

theorem Smooth.comp_smoothOn (hg : Smooth n g) (hf : SmoothOn n f s) : SmoothOn n (g ∘ f) s :=
  hg.smoothOn.comp hf (mapsTo_univ ..)

theorem Smooth.comp (hg : Smooth n g) (hf : Smooth n f) : Smooth n (g ∘ f) :=
  fun x ↦ hg.comp_smoothAt (hf x)

end Comp

/-! ## Products -/

section Prod
variable {g : X → Z} {u : Set (Y × Z)} {p : Y × Z}

theorem Space.Fits.prodMk (hf : Fits n f s x) (hg : Fits n g s x) :
    Fits n (fun x ↦ (f x, g x)) s x where
  continuous := hf.continuous.prodMk hg.continuous
  parameter_map := by
    obtain ⟨p, hp, hpe⟩ := hf.parameter_map
    obtain ⟨q, hq, hqe⟩ := hg.parameter_map
    refine ⟨fun i ↦ (p i, q i), ?_, ?_⟩
    · filter_upwards [hp, hq] with _ hp' hq' using hp'.prodMk hq'
    · filter_upwards [hpe, hqe] with _ hp' hq' using Prod.ext hp' hq'
  chart k hk := by
    obtain ⟨a, ha, hae⟩ := hf.chart k hk
    obtain ⟨b, hb, hbe⟩ := hg.chart k hk
    refine ⟨fun i z ↦ (a i z, b i z), ha.prodMk hb, ?_⟩
    filter_upwards [hae, hbe] with _ ha' hb' using Prod.ext ha' hb'

@[jet] theorem SmoothWithin.prodMk (hf : SmoothWithin n f s x) (hg : SmoothWithin n g s x) :
    SmoothWithin n (fun x ↦ (f x, g x)) s x :=
  ⟨(hf.test.and hg.test).mono fun _ h ↦ h.1.prodMk h.2⟩

theorem SmoothAt.prodMk (hf : SmoothAt n f x) (hg : SmoothAt n g x) :
    SmoothAt n (fun x ↦ (f x, g x)) x :=
  SmoothWithin.prodMk hf hg

theorem SmoothOn.prodMk (hf : SmoothOn n f s) (hg : SmoothOn n g s) :
    SmoothOn n (fun x ↦ (f x, g x)) s :=
  fun x hx ↦ (hf x hx).prodMk (hg x hx)

theorem Smooth.prodMk (hf : Smooth n f) (hg : Smooth n g) : Smooth n (fun x ↦ (f x, g x)) :=
  fun x ↦ (hf x).prodMk (hg x)

theorem fits_fst : Fits n Prod.fst u p where
  continuous := continuousWithinAt_fst
  parameter_map := ⟨Prod.fst, .of_forall fun _ ↦ continuousAt_fst, .of_forall fun _ ↦ rfl⟩
  chart _ _ := ⟨fun _ ↦ Prod.fst, Parametric.of_contDiff contDiff_fst, .of_forall fun _ ↦ rfl⟩

theorem smooth_fst : Smooth n (Prod.fst : Y × Z → Y) := smooth_iff_fits.mpr fun _ ↦ fits_fst
theorem smoothOn_fst : SmoothOn n Prod.fst u := smooth_fst.smoothOn
theorem smoothAt_fst : SmoothAt n Prod.fst p := smooth_fst.smoothAt
theorem smoothWithin_fst : SmoothWithin n Prod.fst u p := smooth_fst.smoothWithin

@[jet] theorem SmoothWithin.fst {f : X → Y × Z} (hf : SmoothWithin n f s x) : SmoothWithin n (fun x ↦ (f x).1) s x :=
  smooth_fst.comp_smoothWithin hf

theorem SmoothAt.fst {f : X → Y × Z} (hf : SmoothAt n f x) : SmoothAt n (fun x ↦ (f x).1) x :=
  smooth_fst.comp_smoothAt hf

theorem SmoothOn.fst {f : X → Y × Z} (hf : SmoothOn n f s) : SmoothOn n (fun x ↦ (f x).1) s :=
  smooth_fst.comp_smoothOn hf

theorem Smooth.fst {f : X → Y × Z} (hf : Smooth n f) : Smooth n (fun x ↦ (f x).1) :=
  smooth_fst.comp hf

theorem fits_snd : Fits n Prod.snd u p where
  continuous := continuousWithinAt_snd
  parameter_map := ⟨Prod.snd, .of_forall fun _ ↦ continuousAt_snd, .of_forall fun _ ↦ rfl⟩
  chart _ _ := ⟨fun _ ↦ Prod.snd, Parametric.of_contDiff contDiff_snd, .of_forall fun _ ↦ rfl⟩

theorem smooth_snd : Smooth n (Prod.snd : Y × Z → Z) := smooth_iff_fits.mpr fun _ ↦ fits_snd
theorem smoothOn_snd : SmoothOn n Prod.snd u := smooth_snd.smoothOn
theorem smoothAt_snd : SmoothAt n Prod.snd p := smooth_snd.smoothAt
theorem smoothWithin_snd : SmoothWithin n Prod.snd u p := smooth_snd.smoothWithin

@[jet] theorem SmoothWithin.snd {f : X → Y × Z} (hf : SmoothWithin n f s x) : SmoothWithin n (fun x ↦ (f x).2) s x :=
  smooth_snd.comp_smoothWithin hf

theorem SmoothAt.snd {f : X → Y × Z} (hf : SmoothAt n f x) : SmoothAt n (fun x ↦ (f x).2) x :=
  smooth_snd.comp_smoothAt hf

theorem SmoothOn.snd {f : X → Y × Z} (hf : SmoothOn n f s) : SmoothOn n (fun x ↦ (f x).2) s :=
  smooth_snd.comp_smoothOn hf

theorem Smooth.snd {f : X → Y × Z} (hf : Smooth n f) : Smooth n (fun x ↦ (f x).2) :=
  smooth_snd.comp hf

end Prod

section Pi
variable {ι : Type*} [Fintype ι] {V : ι → Type*}
  [∀ i, TopologicalSpace (V i)] [∀ i, Space (V i)]
variable {g : X → ∀ i, V i}

theorem fits_pi (hg : ∀ i, Fits n (fun x ↦ g x i) s x) : Fits n g s x where
  continuous := continuousWithinAt_pi.mpr fun i ↦ (hg i).continuous
  parameter_map := by
    choose p hp hpe using fun i ↦ (hg i).parameter_map
    refine ⟨fun q i ↦ p i q, ?_, ?_⟩
    · filter_upwards [eventually_all.mpr hp] with _ hp' using continuousAt_pi.mpr hp'
    · filter_upwards [eventually_all.mpr hpe] with _ hpe' using funext hpe'
  chart k hk := by
    choose a ha hae using fun i ↦ (hg i).chart k hk
    refine ⟨fun q z i ↦ a i q z, Parametric.pi ?_, ?_⟩
    · exact ha
    · filter_upwards [eventually_all.mpr hae] with _ hae' using funext hae'

theorem fits_apply {u : Set (∀ i, V i)} {p : ∀ i, V i} (i : ι) :
    Fits n (fun f ↦ f i) u p where
  continuous := (continuous_apply i).continuousWithinAt
  parameter_map := ⟨fun q ↦ q i, .of_forall fun _ ↦ (continuous_apply i).continuousAt,
    .of_forall fun _ ↦ rfl⟩
  chart _ _ :=
    ⟨fun _ z ↦ z i, Parametric.of_contDiff ((ContinuousLinearMap.proj
      (R := ℝ) (φ := fun j ↦ ambient (V j)) i).contDiff), .of_forall fun _ ↦ rfl⟩

theorem smooth_apply (i : ι) : Smooth n (fun f : ∀ i, V i ↦ f i) :=
  smooth_iff_fits.mpr fun _ ↦ fits_apply i

theorem SmoothWithin.apply (hg : SmoothWithin n g s x) (i : ι) : SmoothWithin n (fun x ↦ g x i) s x :=
  (smooth_apply i).comp_smoothWithin hg

theorem SmoothAt.apply (hg : SmoothAt n g x) (i : ι) : SmoothAt n (fun x ↦ g x i) x :=
  (smooth_apply i).comp_smoothAt hg

theorem SmoothOn.apply (hg : SmoothOn n g s) (i : ι) : SmoothOn n (fun x ↦ g x i) s :=
  (smooth_apply i).comp_smoothOn hg

theorem Smooth.apply (hg : Smooth n g) (i : ι) : Smooth n (fun x ↦ g x i) :=
  (smooth_apply i).comp hg

theorem smoothWithin_pi : SmoothWithin n g s x ↔ ∀ i, SmoothWithin n (fun x ↦ g x i) s x :=
  ⟨SmoothWithin.apply, fun h ↦
    ⟨(eventually_all.mpr fun i ↦ (h i).test).mono fun _ hy ↦ fits_pi hy⟩⟩

theorem SmoothAt.pi (hg : ∀ i, SmoothAt n (fun x ↦ g x i) x) : SmoothAt n g x :=
  smoothWithin_pi.mpr hg

theorem SmoothWithin.pi (hg : ∀ i, SmoothWithin n (fun x ↦ g x i) s x) : SmoothWithin n g s x :=
  smoothWithin_pi.mpr hg

theorem smoothAt_pi : SmoothAt n g x ↔ ∀ i, SmoothAt n (fun x ↦ g x i) x := smoothWithin_pi

theorem smoothOn_pi : SmoothOn n g s ↔ ∀ i, SmoothOn n (fun x ↦ g x i) s :=
  ⟨SmoothOn.apply, fun h x hx ↦ SmoothWithin.pi fun i ↦ h i x hx⟩

theorem smooth_pi : Smooth n g ↔ ∀ i, Smooth n (fun x ↦ g x i) :=
  ⟨Smooth.apply, fun h x ↦ SmoothAt.pi fun i ↦ h i x⟩

end Pi

/-! ## Normed spaces -/

section Normed
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f : E → F} {s : Set E} {x : E}

theorem SmoothAt.of_eventually_contDiffAt (h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ n f y) : SmoothAt n f x := by
  rw [smoothAt_iff]
  filter_upwards [eventually_eventually_nhds.mpr h] with y hy
  refine ⟨hy.self_of_nhds.continuousAt.continuousWithinAt,
    ⟨fun _ ↦ (0 : F), .of_forall fun _ ↦ continuousAt_const, .of_forall fun _ ↦ rfl⟩, ?_⟩
  intro k hk
  exact ⟨fun _ ↦ f, (Parametric.of_contDiffNear hy).mono hk, .of_forall fun _ ↦ rfl⟩

theorem SmoothAt.of_contDiffAt (h : ContDiffAt ℝ n f x) (hn : n ≠ ⊤) : SmoothAt n f x :=
  .of_eventually_contDiffAt (h.eventually (WithTop.coe_eq_coe.not.mpr hn))

theorem SmoothAt.of_contDiffOn (h : ContDiffOn ℝ n f s) (hs : s ∈ 𝓝 x) : SmoothAt n f x :=
  .of_eventually_contDiffAt ((eventually_eventually_nhds.mpr (eventually_mem_set.mpr hs)).mono
    fun _ hy ↦ h.contDiffAt hy)

theorem Smooth.of_contDiff (h : ContDiff ℝ n f) : Smooth n f :=
  fun _ ↦ SmoothAt.of_eventually_contDiffAt (.of_forall fun _ ↦ h.contDiffAt)

theorem SmoothAt.of_contDiff (h : ContDiff ℝ n f) : SmoothAt n f x :=
  (Smooth.of_contDiff h).smoothAt

theorem SmoothWithin.of_contDiff (h : ContDiff ℝ n f) : SmoothWithin n f s x :=
  (Smooth.of_contDiff h).smoothWithin

/-- Each finite order admits a local extension. -/
theorem SmoothWithin.extend (h : SmoothWithin n f s x) {k : ℕ} (hk : ↑k ≤ n) :
    ∃ g, SmoothAt k g x ∧ f =ᶠ[𝓝[insert x s] x] g := by
  obtain ⟨g, hg, he⟩ := h.insert_self.fits.chart k hk
  exact ⟨g (parameter x), SmoothAt.of_contDiffAt hg.contDiffAt (by simp), he.mono fun _ hy ↦ hy.symm⟩

theorem SmoothWithin.contDiffWithinAt (h : SmoothWithin n f s x) : ContDiffWithinAt ℝ n f s x := by
  have H (k : ℕ) (hk : ↑k ≤ n) : ContDiffWithinAt ℝ (k : ℕ∞) f s x := by
    obtain ⟨g, hg, he⟩ := h.insert_self.fits.chart k hk
    have hd : ContDiffAt ℝ (k : ℕ∞) (g (parameter x)) x := hg.contDiffAt
    exact hd.contDiffWithinAt.congr_of_eventuallyEq_insert (he.mono fun _ hy ↦ hy.symm)
  cases n with
  | top =>
    exact contDiffWithinAt_infty.mpr fun k ↦ by exact_mod_cast H k le_top
  | coe k => exact H k le_rfl

theorem SmoothAt.contDiffAt (h : SmoothAt n f x) : ContDiffAt ℝ n f x :=
  SmoothWithin.contDiffWithinAt h

theorem SmoothOn.contDiffOn (h : SmoothOn n f s) : ContDiffOn ℝ n f s :=
  fun x hx ↦ (h x hx).contDiffWithinAt

theorem Smooth.contDiff (h : Smooth n f) : ContDiff ℝ n f :=
  contDiff_iff_contDiffAt.mpr fun x ↦ (h x).contDiffAt

theorem smooth_iff : Smooth n f ↔ ContDiff ℝ n f := ⟨Smooth.contDiff, Smooth.of_contDiff⟩

theorem smoothAt_iff_contDiffAt (hn : n ≠ ⊤) : SmoothAt n f x ↔ ContDiffAt ℝ n f x :=
  ⟨SmoothAt.contDiffAt, fun h ↦ SmoothAt.of_contDiffAt h hn⟩

theorem smoothOn_iff_contDiffOn (hs : IsOpen s) : SmoothOn n f s ↔ ContDiffOn ℝ n f s :=
  ⟨SmoothOn.contDiffOn, fun h _ hx ↦ (SmoothAt.of_contDiffOn h (hs.mem_nhds hx)).smoothWithin⟩

end Normed

/-! ## Induced spaces -/

section Induced
variable {W : Type v} [TopologicalSpace W] {i : W → Y} {g : X → W}

theorem smooth_induced (hi : Continuous i) :
    letI := Space.induced i hi; Smooth n i := by
  let := Space.induced i hi
  refine smooth_iff_fits.mpr fun w ↦ ⟨hi.continuousWithinAt, ?_, ?_⟩
  · exact ⟨id, .of_forall fun _ ↦ continuousAt_id, .of_forall fun _ ↦ rfl⟩
  · exact fun _ _ ↦ ⟨fun _ a ↦ a, Parametric.id, .of_forall fun _ ↦ rfl⟩

theorem plain_induced [Unparameterized Y] (hi : Continuous i) :
    letI := Space.induced i hi; Unparameterized W := by
  let := Space.induced i hi
  exact ⟨fun x y ↦ Unparameterized.leaf (i x) (i y)⟩

theorem fits_induced_iff (hi : IsInducing i) :
    letI := Space.induced i hi.continuous; Fits n g s x ↔ Fits n (i ∘ g) s x := by
  let := Space.induced i hi.continuous
  exact ⟨fun h ↦ ⟨hi.continuousWithinAt_iff.mp h.continuous, h.parameter_map, h.chart⟩,
         fun h ↦ ⟨hi.continuousWithinAt_iff.mpr h.continuous, h.parameter_map, h.chart⟩⟩

theorem smoothWithin_induced_iff (hi : IsInducing i) :
    letI := Space.induced i hi.continuous; SmoothWithin n g s x ↔ SmoothWithin n (i ∘ g) s x := by
  let := Space.induced i hi.continuous
  rw [smoothWithin_iff, smoothWithin_iff]
  simp_rw [fits_induced_iff hi]

theorem smoothAt_induced_iff (hi : IsInducing i) :
    letI := Space.induced i hi.continuous; SmoothAt n g x ↔ SmoothAt n (i ∘ g) x :=
  smoothWithin_induced_iff hi

theorem smoothOn_induced_iff (hi : IsInducing i) :
    letI := Space.induced i hi.continuous; SmoothOn n g s ↔ SmoothOn n (i ∘ g) s :=
  forall₂_congr fun _ _ ↦ smoothWithin_induced_iff hi

theorem smooth_induced_iff (hi : IsInducing i) :
    letI := Space.induced i hi.continuous; Smooth n g ↔ Smooth n (i ∘ g) :=
  forall_congr' fun _ ↦ smoothAt_induced_iff hi

variable {f : Y → X} {u : Set W} {w : W}

theorem fits_comp_induced_iff (hi : IsInducing i) :
    letI := Space.induced i hi.continuous
    Fits n (f ∘ i) u w ↔ Fits n f (i '' u) (i w) := by
  let := Space.induced i hi.continuous
  have hc : ContinuousWithinAt (f ∘ i) u w ↔ ContinuousWithinAt f (i '' u) (i w) := by
    unfold ContinuousWithinAt
    rw [← hi.map_nhdsWithin_eq, tendsto_map'_iff]
    rfl
  constructor
  · intro h
    refine ⟨hc.mp h.continuous, ?_, ?_⟩
    · rw [← hi.map_nhdsWithin_eq]
      exact h.parameter_map
    · rw [← hi.map_nhdsWithin_eq]
      exact h.chart
  · intro h
    have hb := h.parameter_map
    have hd := h.chart
    rw [← hi.map_nhdsWithin_eq] at hb hd
    exact ⟨hc.mpr h.continuous, hb, hd⟩

theorem smoothWithin_comp_induced_iff (hi : IsInducing i) :
    letI := Space.induced i hi.continuous
    SmoothWithin n (f ∘ i) u w ↔ SmoothWithin n f (i '' u) (i w) := by
  let := Space.induced i hi.continuous
  rw [smoothWithin_iff, smoothWithin_iff, ← image_insert_eq, ← hi.map_nhdsWithin_eq, eventually_map]
  simp_rw [fits_comp_induced_iff hi]

theorem smoothAt_comp_induced_iff (hi : IsInducing i) :
    letI := Space.induced i hi.continuous
    SmoothAt n (f ∘ i) w ↔ SmoothWithin n f (range i) (i w) := by
  let := Space.induced i hi.continuous
  rw [SmoothAt, smoothWithin_comp_induced_iff hi, image_univ]

theorem smooth_comp_induced_iff (hi : IsInducing i) :
    letI := Space.induced i hi.continuous
    Smooth n (f ∘ i) ↔ SmoothOn n f (range i) := by
  let := Space.induced i hi.continuous
  rw [SmoothOn, forall_mem_range, Smooth]
  exact forall_congr' fun _ ↦ smoothAt_comp_induced_iff hi

end Induced

section Subtype
variable {p : Y → Prop} {g : X → Subtype p}

theorem smooth_subtype_val : Smooth n (Subtype.val : Subtype p → Y) :=
  smooth_induced continuous_subtype_val

theorem smoothWithin_subtype_iff : SmoothWithin n g s x ↔ SmoothWithin n (fun x ↦ (g x).val) s x :=
  smoothWithin_induced_iff IsEmbedding.subtypeVal.isInducing

theorem smoothAt_subtype_iff : SmoothAt n g x ↔ SmoothAt n (fun x ↦ (g x).val) x :=
    smoothWithin_subtype_iff

theorem smoothOn_subtype_iff : SmoothOn n g s ↔ SmoothOn n (fun x ↦ (g x).val) s :=
  smoothOn_induced_iff IsEmbedding.subtypeVal.isInducing

theorem smooth_subtype_iff : Smooth n g ↔ Smooth n (fun x ↦ (g x).val) :=
  smooth_induced_iff IsEmbedding.subtypeVal.isInducing

@[jet low] theorem SmoothWithin.subtype_val (h : SmoothWithin n g s x) :
    SmoothWithin n (fun x ↦ (g x).val) s x :=
  smoothWithin_subtype_iff.mp h

@[jet low] theorem SmoothWithin.subtype_mk (h : SmoothWithin n f s x) (hp : ∀ x, p (f x)) :
    SmoothWithin n (fun x ↦ (⟨f x, hp x⟩ : Subtype p)) s x :=
  smoothWithin_subtype_iff.mpr h

theorem smoothAt_restrict_iff {x : s} : SmoothAt n
    (s.domRestrict f) x ↔ SmoothWithin n f s x.val := by
  simpa using! smoothAt_comp_induced_iff (f := f) (w := x) (n := n) IsInducing.subtypeVal

theorem smooth_restrict_iff : Smooth n (s.domRestrict f) ↔ SmoothOn n f s := by
  simpa using! smooth_comp_induced_iff (f := f) (n := n) (IsInducing.subtypeVal (t := s))

end Subtype

/-! ## Leaves and parameters -/

@[refl] theorem SameLeaf.refl (x : X) : SameLeaf x x := rfl

@[symm] theorem SameLeaf.symm {x y : X} (h : SameLeaf x y) : SameLeaf y x := Eq.symm h

theorem SameLeaf.trans {x y z : X} (h : SameLeaf x y) (h' : SameLeaf y z) : SameLeaf x z :=
  Eq.trans h h'

theorem SameLeaf.eq {x y : X} (h : SameLeaf x y) : parameter x = parameter y := h

theorem leaf_prod {x y : X × Y} : SameLeaf x y ↔ SameLeaf x.1 y.1 ∧ SameLeaf x.2 y.2 :=
  Prod.ext_iff

theorem leaf_subtype {p : X → Prop} {x y : Subtype p} :
    SameLeaf x y ↔ SameLeaf x.val y.val := Iff.rfl

theorem SmoothWithin.eventually_leaf (h : SmoothWithin n f s x) :
    ∀ᶠ y in 𝓝[s] x, SameLeaf y x → SameLeaf (f y) (f x) := by
  obtain ⟨p, _, he⟩ := h.insert_self.fits.parameter_map
  have hx := he.self_of_nhdsWithin (mem_insert ..)
  filter_upwards [he.filter_mono (nhdsWithin_mono _ (subset_insert ..))]
    with _ hy hyx using hy.symm.trans ((congrArg p hyx.eq).trans hx)

theorem SmoothAt.eventually_leaf (h : SmoothAt n f x) :
    ∀ᶠ y in 𝓝 x, SameLeaf y x → SameLeaf (f y) (f x) := by
  simpa only [nhdsWithin_univ] using SmoothWithin.eventually_leaf h

section
variable {P Q : Type*}

/-- Tag a value as a pure parameter. -/
@[expose, implicit_reducible] def Param.mk (p : P) : Param P := p

/-- Untag. -/
@[expose, implicit_reducible] def Param.val (p : Param P) : P := p

@[simp] theorem Param.val_mk (p : P) : (Param.mk p).val = p := rfl

@[simp] theorem Param.mk_val (p : Param P) : Param.mk p.val = p := rfl

instance [Zero P] : Zero (Param P) := ⟨Param.mk 0⟩
instance [One P] : One (Param P) := ⟨Param.mk 1⟩
instance [Nonempty P] : Nonempty (Param P) := ‹Nonempty P›
instance [Subsingleton P] : Subsingleton (Param P) := ‹Subsingleton P›

variable [TopologicalSpace P] [TopologicalSpace Q]

instance [T1Space P] : T1Space (Param P) :=
  ‹T1Space P›
instance [T2Space P] : T2Space (Param P) :=
  ‹T2Space P›
instance [RegularSpace P] : RegularSpace (Param P) :=
  ‹RegularSpace P›
instance [FirstCountableTopology P] : FirstCountableTopology (Param P) :=
  ‹FirstCountableTopology P›
instance [SecondCountableTopology P] : SecondCountableTopology (Param P) :=
  ‹SecondCountableTopology P›
instance [CompactSpace P] : CompactSpace (Param P) :=
  ‹CompactSpace P›
instance [LocallyCompactSpace P] : LocallyCompactSpace (Param P) :=
  ‹LocallyCompactSpace P›
instance [PreconnectedSpace P] : PreconnectedSpace (Param P) :=
  ‹PreconnectedSpace P›
instance [ConnectedSpace P] : ConnectedSpace (Param P) :=
  ‹ConnectedSpace P›
instance [DiscreteTopology P] : DiscreteTopology (Param P) :=
  ‹DiscreteTopology P›

theorem leaf_param {x y : Param P} : SameLeaf x y ↔ x = y := Iff.rfl

@[fun_prop] theorem Param.continuous_mk : Continuous (Param.mk : P → Param P) :=
  continuous_id'

@[fun_prop] theorem Param.continuous_val : Continuous (Param.val : Param P → P) :=
  continuous_id'

/-- Criterion into a pure parameter: one dependence function near the base position. -/
theorem smoothWithin_into_param_iff {f : X → Param P} : SmoothWithin n f s x ↔
    ∃ p : parameters X → Param P, (∀ᶠ i in 𝓝 (parameter x), ContinuousAt p i) ∧
      ∀ᶠ y in 𝓝[insert x s] x, p (parameter y) = f y := by
  refine ⟨fun h ↦ h.insert_self.fits.parameter_map, ?_⟩
  rintro ⟨p, hp, he⟩
  suffices SmoothWithin n (p ∘ parameter) s x from
    this.congr_of_eventuallyEq_insert (he.mono fun _ ↦ Eq.symm)
  constructor
  have hc : Continuous (parameter (X := X)) := continuous_parameter
  filter_upwards [hc.continuousWithinAt.tendsto.eventually (eventually_eventually_nhds.mpr hp)]
    with y hy
  exact ⟨(hy.self_of_nhds.comp hc.continuousAt).continuousWithinAt,
    ⟨p, hy, .of_forall fun _ ↦ rfl⟩,
    fun _ _ ↦ ⟨fun _ _ ↦ .unit, Parametric.const, .of_forall fun _ ↦ rfl⟩⟩

theorem smoothAt_reparam {f : P → Q} {x : P} (hf : ∀ᶠ y in 𝓝 x, ContinuousAt f y) :
    SmoothAt n (X := Param P) (Y := Param Q) f x :=
  smoothWithin_into_param_iff.mpr ⟨f, hf, .of_forall fun _ ↦ rfl⟩

theorem smooth_reparam {f : P → Q} (hf : Continuous f) :
    Smooth n (X := Param P) (Y := Param Q) f :=
  fun _ ↦ smoothAt_reparam (.of_forall fun _ ↦ hf.continuousAt)

theorem smooth_reparam_iff {f : Param P → Param Q} : Smooth n f ↔ Continuous f :=
  ⟨Smooth.continuous, fun h ↦ smooth_reparam (P := P) (Q := Q) h⟩

end

theorem smooth_pos : Smooth n (Y := Param (parameters X)) (parameter (X := X)) :=
  fun _ ↦ smoothWithin_into_param_iff.mpr ⟨Param.mk, .of_forall fun _ ↦ Param.continuous_mk.continuousAt,
    .of_forall fun _ ↦ rfl⟩

@[jet] theorem SmoothWithin.pos_param (h : SmoothWithin n f s x) :
    SmoothWithin n (fun x ↦ Param.mk (parameter (f x))) s x :=
  smooth_pos.comp_smoothWithin h

end Yamabe.Manifolds

end

end OAI
