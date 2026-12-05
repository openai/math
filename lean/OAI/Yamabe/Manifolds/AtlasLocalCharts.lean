module

import Mathlib.Analysis.Calculus.ContDiff.Basic
public import OAI.Yamabe.Manifolds.AtlasLocalHomeomorphism
public import OAI.Yamabe.Manifolds.SpaceLocalDiffeomorphism
public import OAI.Yamabe.Manifolds.Space.Basic

namespace OAI

/-!
# Local diffeomorphisms

* `LocalInverseWithin`: explicitly paired inverse germs on subsets
* `LocalInverseAt`: explicitly paired inverse germs
* `LocalDiffeomorphismAt`: diffeomorphism germ (inverse exists)
-/

public section

open Set Filter Topology

namespace Yamabe.Manifolds

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [Space X] [Space Y] [Space Z]
variable {n m : ℕ∞} {f f' : X → Y} {g g' : Y → X} {x : X} {y : Y}
  {s s' : Set X} {t t' : Set Y}

namespace LocalInverseWithin

variable (h : LocalInverseWithin n f g s t x)
include h

theorem maps_mem : f x ∈ t := h.maps.self_of_nhdsWithin h.mem

theorem eq : g (f x) = x := h.left.self_of_nhdsWithin h.mem

theorem tendsto : Tendsto f (𝓝[s] x) (𝓝[t] (f x)) :=
  tendsto_nhdsWithin_iff.mpr ⟨h.smoothWithin.continuousWithinAt, h.maps⟩

theorem inv_tendsto : Tendsto g (𝓝[t] (f x)) (𝓝[s] x) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨by simpa only [ContinuousWithinAt, h.eq] using h.inv_smoothWithin.continuousWithinAt, h.inv_maps⟩

theorem map_nhds_eq : map f (𝓝[s] x) = 𝓝[t] (f x) :=
  le_antisymm h.tendsto (le_map_of_right_inverse h.right h.inv_tendsto)

theorem eventually_iff {P : Y → Prop} :
    (∀ᶠ w in 𝓝[t] (f x), P w) ↔ ∀ᶠ z in 𝓝[s] x, P (f z) := by
  rw [← h.map_nhds_eq]
  exact eventually_map

theorem of_le (hm : m ≤ n) : LocalInverseWithin m f g s t x :=
  ⟨h.mem, h.smoothWithin.of_le hm, h.inv_smoothWithin.of_le hm, h.maps, h.inv_maps, h.left, h.right⟩

theorem symm : LocalInverseWithin n g f t s (f x) :=
  ⟨h.maps_mem, h.inv_smoothWithin, by rw [h.eq]; exact h.smoothWithin,
    h.inv_maps, by rw [h.eq]; exact h.maps, h.right, by rw [h.eq]; exact h.left⟩

theorem eventually : ∀ᶠ z in 𝓝[s] x, LocalInverseWithin n f g s t z := by
  filter_upwards [eventually_mem_nhdsWithin, h.smoothWithin.eventually, h.tendsto.eventually h.inv_smoothWithin.eventually,
    eventually_eventually_nhdsWithin.mpr h.maps,
    h.tendsto.eventually (eventually_eventually_nhdsWithin.mpr h.inv_maps),
    eventually_eventually_nhdsWithin.mpr h.left,
    h.tendsto.eventually (eventually_eventually_nhdsWithin.mpr h.right)]
    with z hz hz₁ hz₂ hz₃ hz₄ hz₅ hz₆
  exact ⟨hz, hz₁, hz₂, hz₃, hz₄, hz₅, hz₆⟩

theorem congr (hf : f' =ᶠ[𝓝[s] x] f) (hg : g' =ᶠ[𝓝[t] (f x)] g) :
    LocalInverseWithin n f' g' s t x := by
  have hx := hf.eq_of_nhdsWithin h.mem
  refine ⟨h.mem, h.smoothWithin.congr_of_eventuallyEq hf hx, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hx]
    exact h.inv_smoothWithin.congr_of_eventuallyEq_of_mem hg h.maps_mem
  · filter_upwards [hf, h.maps] with z hz hz' using hz.symm ▸ hz'
  · rw [hx]
    filter_upwards [hg, h.inv_maps] with w hw hw' using hw.symm ▸ hw'
  · filter_upwards [hf, h.tendsto.eventually hg, h.left] with z hz he hl
    rw [hz, he, hl]
  · rw [hx]
    filter_upwards [hg, h.inv_tendsto.eventually hf, h.right] with w hw he hr
    rw [hw, he, hr]

theorem restrict (hx : x ∈ s') (hs : s ∈ 𝓝[s'] x) (ht : t ∈ 𝓝[t'] (f x))
    (hm : ∀ᶠ z in 𝓝[s'] x, f z ∈ t') (hn : ∀ᶠ w in 𝓝[t'] (f x), g w ∈ s') :
    LocalInverseWithin n f g s' t' x :=
  ⟨hx, h.smoothWithin.mono_of_mem_nhdsWithin hs, h.inv_smoothWithin.mono_of_mem_nhdsWithin ht, hm, hn,
    h.left.filter_mono (nhdsWithin_le_of_mem hs),
    h.right.filter_mono (nhdsWithin_le_of_mem ht)⟩

theorem localInverseAt (hs : s ∈ 𝓝 x) (ht : t ∈ 𝓝 (f x)) : LocalInverseAt n f g x :=
  ⟨h.smoothWithin.smoothAt hs, h.inv_smoothWithin.smoothAt ht, by simpa only [nhdsWithin_eq_nhds.mpr hs] using h.left,
    by simpa only [nhdsWithin_eq_nhds.mpr ht] using h.right⟩

omit h

protected theorem id (hx : x ∈ s) : LocalInverseWithin n id id s s x :=
  ⟨hx, smoothWithin_id, smoothWithin_id, eventually_mem_nhdsWithin, eventually_mem_nhdsWithin,
    Eventually.of_forall (fun _ ↦ rfl), Eventually.of_forall (fun _ ↦ rfl)⟩

protected theorem comp {k : Y → Z} {l : Z → Y} {u : Set Z}
    (hk : LocalInverseWithin n k l t u (f x)) (hf : LocalInverseWithin n f g s t x) :
    LocalInverseWithin n (k ∘ f) (g ∘ l) s u x := by
  refine ⟨hf.mem, hk.smoothWithin.comp' hf.smoothWithin hf.maps,
    hf.inv_smoothWithin.comp'_of_eq hk.inv_smoothWithin hk.inv_maps hk.eq,
    hf.tendsto.eventually hk.maps, hk.inv_tendsto.eventually hf.inv_maps, ?_, ?_⟩
  · filter_upwards [hf.tendsto.eventually hk.left, hf.left] with z he hl
    exact (congrArg g he).trans hl
  · filter_upwards [hk.inv_tendsto.eventually hf.right, hk.right] with z he hr
    exact (congrArg k he).trans hr

end LocalInverseWithin

namespace LocalInverseAt

theorem localInverseWithin (h : LocalInverseAt n f g x) : LocalInverseWithin n f g univ univ x :=
  ⟨trivial, h.smoothAt.smoothWithin, h.inv_smoothAt.smoothWithin,
    Eventually.of_forall (fun _ ↦ trivial), Eventually.of_forall (fun _ ↦ trivial),
    h.left.filter_mono nhdsWithin_le_nhds, h.right.filter_mono nhdsWithin_le_nhds⟩

theorem iff_localInverseWithin : LocalInverseAt n f g x ↔ LocalInverseWithin n f g univ univ x :=
  ⟨localInverseWithin, fun h ↦ h.localInverseAt univ_mem univ_mem⟩

variable (h : LocalInverseAt n f g x)
include h

theorem eq : g (f x) = x := h.left.self_of_nhds

theorem inv_tendsto : Tendsto g (𝓝 (f x)) (𝓝 x) := by
  simpa only [ContinuousAt, h.eq] using h.inv_smoothAt.continuousAt

theorem exists_partialHomeomorph :
    ∃ e : OpenPartialHomeomorph X Y, x ∈ e.source ∧ f = e ∧ g = e.symm :=
  LocalHomeomorphismAt.partialHomeomorph_of_inverse (h.smoothAt.eventually.mono (fun _ hz ↦ hz.continuousAt))
    (h.inv_smoothAt.eventually.mono (fun _ hw ↦ hw.continuousAt)) h.left h.right

theorem localHomeomorphismAt : LocalHomeomorphismAt f x := by
  obtain ⟨e, hx, he, -⟩ := h.exists_partialHomeomorph
  exact ⟨e, hx, he⟩

theorem localDiffeomorphismAt : LocalDiffeomorphismAt n f x := ⟨_, h⟩

theorem symm : LocalInverseAt n g f (f x) :=
  iff_localInverseWithin.mpr h.localInverseWithin.symm

theorem of_le (hm : m ≤ n) : LocalInverseAt m f g x :=
  iff_localInverseWithin.mpr (h.localInverseWithin.of_le hm)

theorem congr (hf : f' =ᶠ[𝓝 x] f) (hg : g' =ᶠ[𝓝 (f x)] g) :
    LocalInverseAt n f' g' x :=
  iff_localInverseWithin.mpr (h.localInverseWithin.congr (hf.filter_mono nhdsWithin_le_nhds)
    (hg.filter_mono nhdsWithin_le_nhds))

theorem eventually : ∀ᶠ z in 𝓝 x, LocalInverseAt n f g z := by
  rw [← nhdsWithin_univ]
  exact h.localInverseWithin.eventually.mono (fun _ hz ↦ iff_localInverseWithin.mpr hz)

omit h

protected theorem id : LocalInverseAt n id id x :=
  iff_localInverseWithin.mpr (LocalInverseWithin.id trivial)

protected theorem comp {k : Y → Z} {l : Z → Y}
    (hk : LocalInverseAt n k l (f x)) (hf : LocalInverseAt n f g x) :
    LocalInverseAt n (k ∘ f) (g ∘ l) x :=
  iff_localInverseWithin.mpr (hk.localInverseWithin.comp hf.localInverseWithin)

end LocalInverseAt

namespace LocalDiffeomorphismAt

variable (h : LocalDiffeomorphismAt n f x)
include h

theorem smoothAt : SmoothAt n f x := h.choose_spec.smoothAt

theorem continuousAt : ContinuousAt f x := h.smoothAt.continuousAt

theorem localHomeomorphismAt : LocalHomeomorphismAt f x := h.choose_spec.localHomeomorphismAt

theorem map_nhds_eq : map f (𝓝 x) = 𝓝 (f x) := h.localHomeomorphismAt.map_nhds_eq

theorem of_le (hm : m ≤ n) : LocalDiffeomorphismAt m f x :=
  (h.choose_spec.of_le hm).localDiffeomorphismAt

theorem congr (he : f' =ᶠ[𝓝 x] f) : LocalDiffeomorphismAt n f' x :=
  (h.choose_spec.congr he .rfl).localDiffeomorphismAt

theorem eventually : ∀ᶠ z in 𝓝 x, LocalDiffeomorphismAt n f z :=
  h.choose_spec.eventually.mono (fun _ hz ↦ hz.localDiffeomorphismAt)

theorem of_left (hl : ∀ᶠ z in 𝓝 x, g (f z) = z) : LocalInverseAt n f g x := by
  refine h.choose_spec.congr .rfl (h.localHomeomorphismAt.eventually_iff.mpr ?_)
  filter_upwards [hl, h.choose_spec.left] with z hz hz' using hz.trans hz'.symm

theorem of_right (hg : Tendsto g (𝓝 (f x)) (𝓝 x))
    (hr : ∀ᶠ w in 𝓝 (f x), f (g w) = w) :
    LocalInverseAt n f g x :=
  h.of_left (h.localHomeomorphismAt.left_of_right hg hr)

/-- Smoothness is unchanged under precomposition with a local diffeomorphism. -/
theorem smoothAt_comp_right_iff {k : Y → Z} :
    SmoothAt n (k ∘ f) x ↔ SmoothAt n k (f x) := by
  refine ⟨fun hk ↦ ?_, fun hk ↦ hk.comp h.smoothAt⟩
  obtain ⟨g, hi⟩ := h
  exact (hk.comp_of_eq hi.inv_smoothAt hi.eq).congr_of_eventuallyEq
    (hi.right.mono (fun _ he ↦ congrArg k he.symm))

omit h

/-- Smoothness is unchanged under postcomposition with a local diffeomorphism,
provided continuity. -/
theorem smoothAt_comp_left_iff {k : Y → Z} (hk : LocalDiffeomorphismAt n k (f x))
    (hf : ContinuousAt f x) :
    SmoothAt n (k ∘ f) x ↔ SmoothAt n f x := by
  refine ⟨fun h' ↦ ?_, fun h' ↦ hk.smoothAt.comp h'⟩
  obtain ⟨l, hi⟩ := hk
  exact ((show SmoothAt n l ((k ∘ f) x) from hi.inv_smoothAt).comp h').congr_of_eventuallyEq
    ((hf.eventually hi.left).mono (fun _ he ↦ he.symm))

protected theorem id : LocalDiffeomorphismAt n id x := LocalInverseAt.id.localDiffeomorphismAt

protected theorem comp {k : Y → Z} (hk : LocalDiffeomorphismAt n k (f x))
    (hf : LocalDiffeomorphismAt n f x) :
    LocalDiffeomorphismAt n (k ∘ f) x :=
  (hk.choose_spec.comp hf.choose_spec).localDiffeomorphismAt

theorem comp_of_eq {k : Y → Z} (hk : LocalDiffeomorphismAt n k y)
    (hf : LocalDiffeomorphismAt n f x) (he : f x = y) :
    LocalDiffeomorphismAt n (k ∘ f) x :=
  (show LocalDiffeomorphismAt n k (f x) by rwa [he]).comp hf

theorem of_comp_right {k : Y → Z} (hk : LocalDiffeomorphismAt n (k ∘ f) x)
    (hf : LocalDiffeomorphismAt n f x) :
    LocalDiffeomorphismAt n k (f x) := by
  obtain ⟨g, hi⟩ := hf
  exact (hk.comp_of_eq hi.symm.localDiffeomorphismAt hi.eq).congr
    (hi.right.mono (fun _ he ↦ congrArg k he.symm))

theorem of_comp_left {k : Y → Z} (hkf : LocalDiffeomorphismAt n (k ∘ f) x)
    (hk : LocalDiffeomorphismAt n k (f x)) (hf : ContinuousAt f x) :
    LocalDiffeomorphismAt n f x := by
  obtain ⟨l, hi⟩ := hk
  exact (hi.symm.localDiffeomorphismAt.comp_of_eq hkf rfl).congr
    ((hf.eventually hi.left).mono (fun _ he ↦ he.symm))

theorem comp_right_iff {k : Y → Z} (hf : LocalDiffeomorphismAt n f x) :
    LocalDiffeomorphismAt n (k ∘ f) x ↔ LocalDiffeomorphismAt n k (f x) :=
  ⟨(·.of_comp_right hf), (·.comp hf)⟩

theorem comp_left_iff {k : Y → Z} (hk : LocalDiffeomorphismAt n k (f x)) (hf : ContinuousAt f x) :
    LocalDiffeomorphismAt n (k ∘ f) x ↔ LocalDiffeomorphismAt n f x :=
  ⟨(·.of_comp_left hk hf), hk.comp⟩

end LocalDiffeomorphismAt

section Prod
variable {W : Type*} [TopologicalSpace W] [Space W]
  {k : Z → W} {l : W → Z} {z : Z}

theorem LocalInverseAt.prodMap (hf : LocalInverseAt n f g x) (hk : LocalInverseAt n k l z) :
    LocalInverseAt n (Prod.map f k) (Prod.map g l) (x, z) where
  smoothAt := (hf.smoothAt.comp_of_eq smoothAt_fst rfl).prodMk (hk.smoothAt.comp_of_eq smoothAt_snd rfl)
  inv_smoothAt := (hf.inv_smoothAt.comp_of_eq smoothAt_fst rfl).prodMk (hk.inv_smoothAt.comp_of_eq smoothAt_snd rfl)
  left := by
    filter_upwards [continuousAt_fst.eventually hf.left,
      continuousAt_snd.eventually hk.left] with p hp hq
    exact Prod.ext hp hq
  right := by
    filter_upwards [continuousAt_fst.eventually hf.right,
      continuousAt_snd.eventually hk.right] with p hp hq
    exact Prod.ext hp hq

theorem LocalDiffeomorphismAt.prodMap (hf : LocalDiffeomorphismAt n f x)
    (hk : LocalDiffeomorphismAt n k z) :
    LocalDiffeomorphismAt n (Prod.map f k) (x, z) :=
  (hf.choose_spec.prodMap hk.choose_spec).localDiffeomorphismAt

theorem LocalInverseAt.swap {p : X × Y} : LocalInverseAt n Prod.swap Prod.swap p :=
  ⟨smoothAt_snd.prodMk smoothAt_fst, smoothAt_snd.prodMk smoothAt_fst,
    Eventually.of_forall (fun _ ↦ rfl), Eventually.of_forall (fun _ ↦ rfl)⟩

theorem LocalDiffeomorphismAt.swap {p : X × Y} : LocalDiffeomorphismAt n Prod.swap p :=
    LocalInverseAt.swap.localDiffeomorphismAt

end Prod

/-! ### Induced spaces -/

universe u

section
variable {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] [Space B]
  {j : A → B} {a : A}

theorem LocalHomeomorphismAt.localDiffeomorphismAt_induced (hc : Continuous j)
    (hj : LocalHomeomorphismAt j a) :
    letI := Space.induced j hc; LocalDiffeomorphismAt n j a := by
  obtain ⟨e, ha, rfl⟩ := hj
  let := Space.induced e hc
  refine ⟨e.symm, smooth_induced hc a, ?_, e.eventually_left_inverse ha,
    e.eventually_right_inverse (e.map_source ha)⟩
  have hs : SmoothAt n (e ∘ e.symm) (e a) :=
    smoothAt_id.congr_of_eventuallyEq (e.eventually_right_inverse (e.map_source ha))
  rw [smoothAt_iff] at hs ⊢
  filter_upwards [hs, e.open_target.mem_nhds (e.map_source ha)] with y hy he
  exact ⟨(e.symm.continuousAt he).continuousWithinAt, hy.parameter_map, hy.chart⟩

end

theorem LocalDiffeomorphismAt.subtype_val {z : s} (hs : s ∈ 𝓝 (z : X)) :
    LocalDiffeomorphismAt n ((↑) : s → X) z :=
  (LocalHomeomorphismAt.subtype_val hs).localDiffeomorphismAt_induced continuous_subtype_val

theorem LocalInverseWithin.congr_set (h : LocalInverseWithin n f g s t x)
    (hs : s =ᶠ[𝓝 x] s') (ht : t =ᶠ[𝓝 (f x)] t') :
    LocalInverseWithin n f g s' t' x := by
  have hs' := nhdsWithin_eq_iff_eventuallyEqSet.mpr hs
  have ht' := nhdsWithin_eq_iff_eventuallyEqSet.mpr ht
  have hx : x ∈ s' := (show (x ∈ s) = (x ∈ s') from hs.self_of_nhds) ▸ h.mem
  refine h.restrict hx (by rw [← hs']; exact self_mem_nhdsWithin)
    (by rw [← ht']; exact self_mem_nhdsWithin) ?_ ?_
  · rw [← hs']
    exact h.tendsto.eventually (by rw [ht']; exact eventually_mem_nhdsWithin)
  · rw [← ht']
    exact h.inv_tendsto.eventually (by rw [hs']; exact eventually_mem_nhdsWithin)

theorem LocalInverseAt.inv_preimage (h : LocalInverseAt n f g x) (hx : x ∈ s) :
    LocalInverseWithin n f g s (g ⁻¹' s) x := by
  refine h.localInverseWithin.restrict hx univ_mem univ_mem ?_ eventually_mem_nhdsWithin
  filter_upwards [eventually_mem_nhdsWithin, h.left.filter_mono nhdsWithin_le_nhds]
    with z hz he
  exact show g (f z) ∈ s from he.symm ▸ hz

theorem LocalInverseAt.preimage (h : LocalInverseAt n f g x) (hx : f x ∈ t) :
    LocalInverseWithin n f g (f ⁻¹' t) t x := by
  simpa only [h.eq] using (h.symm.inv_preimage hx).symm

theorem LocalInverseWithin.prodMap {W : Type*} [TopologicalSpace W] [Space W]
    {k : Z → W} {l : W → Z} {u : Set Z} {v : Set W} {z : Z}
    (hf : LocalInverseWithin n f g s t x) (hk : LocalInverseWithin n k l u v z) :
    LocalInverseWithin n (Prod.map f k) (Prod.map g l) (s ×ˢ u) (t ×ˢ v) (x, z) where
  mem := ⟨hf.mem, hk.mem⟩
  smoothWithin := (hf.smoothWithin.comp_of_eq smoothWithin_fst (fun _ hp ↦ hp.1) rfl).prodMk
    (hk.smoothWithin.comp_of_eq smoothWithin_snd (fun _ hp ↦ hp.2) rfl)
  inv_smoothWithin := (hf.inv_smoothWithin.comp_of_eq smoothWithin_fst (fun _ hp ↦ hp.1) rfl).prodMk
    (hk.inv_smoothWithin.comp_of_eq smoothWithin_snd (fun _ hp ↦ hp.2) rfl)
  maps := by
    rw [nhdsWithin_prod_eq]
    exact (hf.maps.prod_mk hk.maps)
  inv_maps := by
    rw [nhdsWithin_prod_eq]
    exact (hf.inv_maps.prod_mk hk.inv_maps)
  left := by
    rw [nhdsWithin_prod_eq]
    exact (hf.left.prod_mk hk.left).mono (fun _ hp ↦ Prod.ext hp.1 hp.2)
  right := by
    rw [nhdsWithin_prod_eq]
    exact (hf.right.prod_mk hk.right).mono (fun _ hp ↦ Prod.ext hp.1 hp.2)

theorem LocalInverseWithin.subtype_val {z : s} {g : X → s} (hg : ∀ y : s, g y = y) :
    LocalInverseWithin n ((↑) : s → X) g univ s z := by
  have hr : ∀ y ∈ s, (g y : X) = y :=
    fun y hy ↦ congrArg Subtype.val (hg ⟨y, hy⟩)
  refine ⟨trivial, smooth_subtype_val.smoothWithin, ?_,
    Eventually.of_forall (fun y ↦ y.property), Eventually.of_forall (fun _ ↦ trivial),
    Eventually.of_forall hg, eventually_nhdsWithin_of_forall hr⟩
  exact smoothWithin_subtype_iff.mpr (smoothWithin_id.congr_of_mem hr z.property)

theorem LocalInverseWithin.exists_subtype_val {z : s} :
    ∃ g, LocalInverseWithin n ((↑) : s → X) g univ s z := by
  classical
  refine ⟨fun x ↦ if h : x ∈ s then ⟨x, h⟩ else z, LocalInverseWithin.subtype_val ?_⟩
  intro y
  rw [dite_eq_left y.property]

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F] {z : E}

theorem LocalInverseAt.cle (e : E ≃L[ℝ] F) : LocalInverseAt n e e.symm z :=
  ⟨(Smooth.of_contDiff e.contDiff).smoothAt, (Smooth.of_contDiff e.symm.contDiff).smoothAt,
    Eventually.of_forall e.symm_apply_apply, Eventually.of_forall e.apply_symm_apply⟩

theorem LocalDiffeomorphismAt.cle (e : E ≃L[ℝ] F) : LocalDiffeomorphismAt n e z :=
    (LocalInverseAt.cle e).localDiffeomorphismAt
end

end Yamabe.Manifolds

end

end OAI
