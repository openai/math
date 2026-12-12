module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.Chart
public import Mathlib.Topology.IsLocalHomeomorph

/-!
# Holomorphic immersions and embeddings

Topological and local analytic predicates on plot spaces. We use split immersions
(split at the level of germs), to have local extension of holomorphic functions.
On manifolds these are the maps with injective differential.
-/

@[expose] public section
noncomputable section

open Filter Topology Function

namespace OAI.NumberTheory.Transcendence.Analytic

variable {X Y Z W : Type*}
  [TopologicalSpace X] [Plots X] [TopologicalSpace Y] [Plots Y]
  [TopologicalSpace Z] [Plots Z] [TopologicalSpace W] [Plots W]

structure HolImmersionAt (f : X → Y) (x : X) : Prop where
  holAt : HolAt f x
  exists_retract : ∃ g, HolAt g (f x) ∧ g ∘ f =ᶠ[𝓝 x] id

def HolImmersion (f : X → Y) : Prop :=
  ∀ x, HolImmersionAt f x

structure HolEmbedding (f : X → Y) : Prop where
  holImmersion : HolImmersion f
  isEmbedding : IsEmbedding f

structure HolIsoAt (f : X → Y) (x : X) : Prop where
  holAt : HolAt f x
  exists_inverse : ∃ g, HolAt g (f x) ∧ g ∘ f =ᶠ[𝓝 x] id ∧ f ∘ g =ᶠ[𝓝 (f x)] id

variable {f f' : X → Y} {g : Y → Z} {x : X} {y : Y} {z : Z}
private theorem regAt_prodMap {p : Z → W} {k : Reg} (hf : RegAt k f x) (hp : RegAt k p z) :
    RegAt k (Prod.map f p) (x,z) :=
  (hf.comp regAt_fst).prodMk (hp.comp regAt_snd)


namespace HolImmersionAt

theorem of_comp (hg : HolAt g (f x)) (hf : HolAt f x)
    (h : HolImmersionAt (g ∘ f) x) : HolImmersionAt f x :=
  ⟨hf, let ⟨_,hr,e⟩ := h.exists_retract; ⟨_,hr.comp (f := g) hg,e⟩⟩

protected theorem id : HolImmersionAt id x := ⟨regAt_id,_,regAt_id,.rfl⟩

theorem congr (h : HolImmersionAt f x) (e : f =ᶠ[𝓝 x] f') : HolImmersionAt f' x :=
  ⟨h.holAt.congr e, let ⟨r,hr,he⟩ := h.exists_retract
                    ⟨r,e.self_of_nhds ▸ hr,(e.symm.fun_comp r).trans he⟩⟩

theorem comp (hg : HolImmersionAt g (f x)) (hf : HolImmersionAt f x) :
    HolImmersionAt (g ∘ f) x := by
  obtain ⟨r,hr,er⟩ := hf.exists_retract
  obtain ⟨s,hs,es⟩ := hg.exists_retract
  refine ⟨hg.holAt.comp hf.holAt, r ∘ s, RegAt.comp ?_ hs,
    ((es.comp_tendsto hf.holAt.continuousAt).fun_comp r).trans er⟩
  rwa [show s ((g ∘ f) x) = _ from es.self_of_nhds]

theorem eventually (h : HolImmersionAt f x) : ∀ᶠ u in 𝓝 x, HolImmersionAt f u := by
  obtain ⟨r,hr,e⟩ := h.exists_retract
  filter_upwards [h.holAt.eventually, h.holAt.continuousAt.tendsto.eventually hr.eventually,
    eventually_eventually_nhds.mpr e] with _ h k e
  exact ⟨h,r,k,e⟩

theorem injOn (h : HolImmersionAt f x) : ∃ s ∈ 𝓝 x, Set.InjOn f s :=
  let ⟨r,_,e⟩ := h.exists_retract
  ⟨_,e,fun _ hx _ hy hxy => hx.symm.trans ((congrArg r hxy).trans hy)⟩

theorem regAt_comp_iff {p : Z → X} {k : Reg} (h : HolImmersionAt f (p z))
    (hp : ContinuousAt p z) : RegAt k (f ∘ p) z ↔ RegAt k p z := by
  obtain ⟨r,hr,e⟩ := h.exists_retract
  exact ⟨fun h' => (hr.of_holAt.comp (f := f ∘ p) h').congr (e.comp_tendsto hp),
    fun h' => h.holAt.of_holAt.comp h'⟩

theorem prodMk (h : HolImmersionAt f x) {p : X → Z} (hp : HolAt p x) :
    HolImmersionAt (fun u => (f u, p u)) x :=
  of_comp regAt_fst (h.holAt.prodMk hp) h

theorem prodMap (h : HolImmersionAt f x) {p : Z → W} (hp : HolImmersionAt p z) :
    HolImmersionAt (Prod.map f p) (x,z) := by
  obtain ⟨r,hr,er⟩ := h.exists_retract
  obtain ⟨s,hs,es⟩ := hp.exists_retract
  refine ⟨regAt_prodMap h.holAt hp.holAt, Prod.map r s, regAt_prodMap hr hs, ?_⟩
  filter_upwards [continuous_fst.continuousAt.tendsto.eventually er,
    continuous_snd.continuousAt.tendsto.eventually es] with _ e e'
  exact Prod.ext e e'

end HolImmersionAt

namespace HolImmersion

theorem holAt (h : HolImmersion f) (x : X) : HolAt f x := (h x).holAt

theorem continuous (h : HolImmersion f) : Continuous f :=
  continuous_iff_continuousAt.mpr fun x => (h.holAt x).continuousAt

theorem isLocallyInjective (h : HolImmersion f) : IsLocallyInjective f :=
  isLocallyInjective_iff_nhds.mpr fun x => (h x).injOn

protected theorem id : HolImmersion (id : X → X) := fun _ => .id

theorem comp (hg : HolImmersion g) (hf : HolImmersion f) : HolImmersion (g ∘ f) :=
  fun _ => (hg _).comp (hf _)

theorem holEmbedding [CompactSpace X] [T2Space Y] (h : HolImmersion f)
    (hi : Injective f) : HolEmbedding f :=
  ⟨h, (h.continuous.isClosedEmbedding hi).isEmbedding⟩

end HolImmersion

namespace HolEmbedding

theorem holAt (h : HolEmbedding f) (x : X) : HolAt f x := h.holImmersion.holAt x
theorem continuous (h : HolEmbedding f) : Continuous f := h.isEmbedding.continuous
theorem injective (h : HolEmbedding f) : Injective f := h.isEmbedding.injective

protected theorem id : HolEmbedding (id : X → X) := ⟨.id, .id⟩

theorem comp (hg : HolEmbedding g) (hf : HolEmbedding f) : HolEmbedding (g ∘ f) :=
  ⟨hg.holImmersion.comp hf.holImmersion, hg.isEmbedding.comp hf.isEmbedding⟩

theorem regAt_comp_iff {p : Z → X} {k : Reg} (h : HolEmbedding f) :
    RegAt k (f ∘ p) z ↔ RegAt k p z :=
  ⟨fun h' => ((h.holImmersion _).regAt_comp_iff
      (h.isEmbedding.continuousAt_iff.mpr h'.continuousAt)).mp h',
   fun h' => (h.holAt _).of_holAt.comp h'⟩

theorem of_comp (hg : ∀ y, HolAt g y) (hf : ∀ x, HolAt f x)
    (h : HolEmbedding (g ∘ f)) : HolEmbedding f := by
  have he : HolImmersion f := fun _ => .of_comp (hg _) (hf _) (h.holImmersion _)
  exact ⟨he, .of_comp he.continuous
    (continuous_iff_continuousAt.mpr fun y => (hg y).continuousAt) h.isEmbedding⟩

theorem comp_iff (hg : HolEmbedding g) :
    HolEmbedding (g ∘ f) ↔ HolEmbedding f :=
  ⟨fun h => .of_comp hg.holAt (fun x => hg.regAt_comp_iff.mp (h.holAt x)) h, hg.comp⟩

theorem prodMk (h : HolEmbedding f) {p : X → Z} (hp : ∀ x, HolAt p x) :
    HolEmbedding (fun u => (f u, p u)) :=
  of_comp (fun _ => regAt_fst) (fun x => (h.holAt x).prodMk (hp x)) h

theorem prodMap (h : HolEmbedding f) {p : Z → W} (hp : HolEmbedding p) :
    HolEmbedding (Prod.map f p) :=
  ⟨fun _ => (h.holImmersion _).prodMap (hp.holImmersion _), h.isEmbedding.prodMap hp.isEmbedding⟩

end HolEmbedding

namespace HolIsoAt

theorem holImmersionAt (h : HolIsoAt f x) : HolImmersionAt f x :=
  ⟨h.holAt, let ⟨_,hr,e,_⟩ := h.exists_inverse; ⟨_,hr,e⟩⟩

theorem map_nhds_eq (h : HolIsoAt f x) : map f (𝓝 x) = 𝓝 (f x) := by
  obtain ⟨g,hg,e,e'⟩ := h.exists_inverse
  have eg : Tendsto g (𝓝 (f x)) (𝓝 x) :=
    hg.continuousAt.tendsto.trans_eq (congrArg nhds e.self_of_nhds)
  refine le_antisymm h.holAt.continuousAt ?_
  simpa only [map_map, map_congr e', map_id] using map_mono (m := f) eg

theorem of_map_nhds (h : HolImmersionAt f x) (hm : 𝓝 (f x) ≤ map f (𝓝 x)) :
    HolIsoAt f x := by
  obtain ⟨g,hg,e⟩ := h.exists_retract
  refine ⟨h.holAt,g,hg,e,?_⟩
  apply Eventually.filter_mono hm
  exact eventually_map.mpr (e.fun_comp f)

protected theorem id : HolIsoAt id x := of_map_nhds .id (by simp)

theorem congr (h : HolIsoAt f x) (e : f =ᶠ[𝓝 x] f') : HolIsoAt f' x :=
  of_map_nhds (h.holImmersionAt.congr e)
    (by rw [← e.self_of_nhds, ← map_congr e, h.map_nhds_eq])

theorem comp (hg : HolIsoAt g (f x)) (hf : HolIsoAt f x) :
    HolIsoAt (g ∘ f) x :=
  of_map_nhds (hg.holImmersionAt.comp hf.holImmersionAt)
    (by rw [← map_map, hf.map_nhds_eq, hg.map_nhds_eq]; exact le_rfl)

theorem exists_chart_subset {s : Set X} (h : HolIsoAt f x) (hs : s ∈ 𝓝 x) :
    ∃ e : Chart X Y, x ∈ e.source ∧ ⇑e = f ∧ e.source ⊆ s := by
  obtain ⟨g,hg,e,e'⟩ := h.exists_inverse
  obtain ⟨U,hU,oU,hx⟩ := mem_nhds_iff.mp (inter_mem hs (e.and h.holAt.eventually))
  obtain ⟨V,hV,oV,hy⟩ := mem_nhds_iff.mp (e'.and hg.eventually)
  refine ⟨RegChart.ofPartialEquiv {
    toFun := f
    invFun := g
    source := U ∩ f ⁻¹' V
    target := V ∩ g ⁻¹' U
    map_source' := fun _ h => ⟨h.2, show (g ∘ f) _ ∈ U by rw [(hU h.1).2.1]; exact h.1⟩
    map_target' := fun _ h => ⟨h.2, show (f ∘ g) _ ∈ V by rw [(hV h.1).1]; exact h.1⟩
    left_inv' := fun _ h => (hU h.1).2.1
    right_inv' := fun _ h => (hV h.1).1
  } ?_ ?_ (fun _ h => (hU h.1).2.2) (fun _ h => (hV h.1).2), ⟨hx,hy⟩,rfl,
    fun _ h => (hU h.1).1⟩
  · exact ContinuousOn.isOpen_inter_preimage
      (fun _ h => (hU h).2.2.continuousAt.continuousWithinAt) oU oV
  · exact ContinuousOn.isOpen_inter_preimage
      (fun _ h => (hV h).2.continuousAt.continuousWithinAt) oV oU

theorem exists_chart (h : HolIsoAt f x) : ∃ e : Chart X Y, x ∈ e.source ∧ ⇑e = f :=
  let ⟨e,a,b,_⟩ := h.exists_chart_subset univ_mem
  ⟨e,a,b⟩

end HolIsoAt

theorem RegChart.holIsoAt (e : Chart X Y) (hx : x ∈ e.source) : HolIsoAt e x :=
  ⟨e.regAt hx, e.symm, e.symm_regAt (e.map_source hx), e.eventually_left_inv hx,
    e.eventually_right_inv (e.map_source hx)⟩

namespace HolIsoAt

theorem hasDim_iff {n : ℕ} (h : HolIsoAt f x) : HasDim x n ↔ HasDim (f x) n := by
  obtain ⟨e,hx,rfl⟩ := h.exists_chart
  exact (e.hasDim_iff hx).symm

theorem cdim_eq (h : HolIsoAt f x) : cdim x = cdim (f x) := by
  by_cases hx : ∃ n, HasDim x n
  · obtain ⟨n,hx⟩ := hx
    rw [hx.cdim_eq, (h.hasDim_iff.mp hx).cdim_eq]
  · have hy : ¬ ∃ n, HasDim (f x) n := by simpa only [h.hasDim_iff] using hx
    rw [cdim, cdim, dite_eq_right hx, dite_eq_right hy]

theorem eventually (h : HolIsoAt f x) : ∀ᶠ u in 𝓝 x, HolIsoAt f u := by
  obtain ⟨e,hx,rfl⟩ := h.exists_chart
  exact (e.open_source.eventually_mem hx).mono fun _ => e.holIsoAt

theorem regAt_comp_iff {k : Reg} (h : HolIsoAt f x) :
    RegAt k (g ∘ f) x ↔ RegAt k g (f x) := by
  obtain ⟨e,hx,rfl⟩ := h.exists_chart
  exact e.regAt_comp_iff (Reg.le_hol _) hx

theorem symm {r : Y → X} (h : HolIsoAt f x) (hr : r ∘ f =ᶠ[𝓝 x] id) :
    HolIsoAt r (f x) := by
  obtain ⟨e,hx,rfl⟩ := h.exists_chart
  refine (e.symm.holIsoAt (e.map_source hx)).congr ?_
  rw [← h.map_nhds_eq, EventuallyEq, eventually_map]
  filter_upwards [e.eventually_left_inv hx, hr] with _ a b using a.trans b.symm

theorem exists_symm (h : HolIsoAt f x) :
    ∃ r, HolIsoAt r (f x) ∧ r ∘ f =ᶠ[𝓝 x] id ∧ f ∘ r =ᶠ[𝓝 (f x)] id :=
  let ⟨r,_,l,t⟩ := h.exists_inverse
  ⟨r,h.symm l,l,t⟩

theorem prodMap (h : HolIsoAt f x) {p : Z → W} (hp : HolIsoAt p z) :
    HolIsoAt (Prod.map f p) (x,z) := by
  obtain ⟨e,hx,rfl⟩ := h.exists_chart
  obtain ⟨e',hz,rfl⟩ := hp.exists_chart
  exact (e.prod e').holIsoAt ⟨hx,hz⟩

theorem holImmersionAt_comp_iff (h : HolIsoAt f x) :
    HolImmersionAt (g ∘ f) x ↔ HolImmersionAt g (f x) := by
  obtain ⟨r,hr,l,t⟩ := h.exists_symm
  have lr : r (f x) = x := l.self_of_nhds
  refine ⟨fun hg => (HolImmersionAt.comp (g := g ∘ f) ?_ hr.holImmersionAt).congr (t.fun_comp g),
    fun hg => hg.comp h.holImmersionAt⟩
  rwa [lr]

theorem comp_iff (h : HolIsoAt f x) :
    HolIsoAt (g ∘ f) x ↔ HolIsoAt g (f x) :=
  ⟨fun hg => of_map_nhds (h.holImmersionAt_comp_iff.mp hg.holImmersionAt)
    (by rw [← h.map_nhds_eq, map_map, hg.map_nhds_eq]; exact le_rfl),
   fun hg => hg.comp h⟩

theorem postcomp_iff (h : HolIsoAt g (f x)) (hf : ContinuousAt f x) :
    HolIsoAt (g ∘ f) x ↔ HolIsoAt f x := by
  obtain ⟨r,hr,l,t⟩ := h.exists_symm
  exact ⟨fun hg => (hr.comp (f := g ∘ f) hg).congr (l.comp_tendsto hf), h.comp⟩

theorem isLocalHomeomorph (h : ∀ x, HolIsoAt f x) : IsLocalHomeomorph f := by
  intro x
  obtain ⟨e,hx,rfl⟩ := (h x).exists_chart
  exact ⟨e.toOpenPartialHomeomorph,hx,rfl⟩

theorem subtype_val {s : Set X} {p : s} (h : s ∈ 𝓝 (p : X)) :
    HolIsoAt Subtype.val p :=
  (Chart.subtype s ⟨_,p.2⟩).holIsoAt (mem_interior_iff_mem_nhds.mpr h)

theorem ofHomeomorph (e : X ≃ₜ Y) (he : HolAt e x) (hs : HolAt e.symm (e x)) :
    HolIsoAt e x :=
  ⟨he, e.symm, hs, .of_forall (e.symm_apply_apply), .of_forall (e.apply_symm_apply)⟩

end HolIsoAt

theorem HolEmbedding.subtype_val {s : Set X} (hs : IsOpen s) :
    HolEmbedding (Subtype.val : s → X) :=
  ⟨fun p => (HolIsoAt.subtype_val (hs.mem_nhds p.2)).holImmersionAt, .subtypeVal⟩

theorem HolEmbedding.ofHomeomorph (e : X ≃ₜ Y) (he : ∀ x, HolAt e x)
    (hs : ∀ y, HolAt e.symm y) : HolEmbedding e :=
  ⟨fun _ => (HolIsoAt.ofHomeomorph e (he _) (hs _)).holImmersionAt, e.isEmbedding⟩

theorem HolEmbedding.holIsoAt_range (h : HolEmbedding f) (x : X) :
    HolIsoAt h.isEmbedding.toHomeomorph x :=
  .of_map_nhds
    (.of_comp regAt_subtype_val (regAt_subtype.mpr (h.holAt x)) (h.holImmersion x))
    (Homeomorph.map_nhds_eq _ x).ge

end OAI.NumberTheory.Transcendence.Analytic
