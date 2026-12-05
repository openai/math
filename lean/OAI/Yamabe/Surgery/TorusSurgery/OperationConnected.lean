module

public import OAI.Yamabe.Surgery.TorusSurgery.OperationData
import OAI.Yamabe.Manifolds.Space.Local
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.Convex.PathConnected

namespace OAI

@[expose] public section
open Set Filter
open scoped Topology

namespace Yamabe.Surgery.TorusSurgery

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- At each point, a neighborhood basis remaining connected and nonempty even after
removing the set. Thus its complement is dense, and still connected if the ambient
space is connected. -/
def Thin (s : Set X) : Prop :=
  ∀ x ∈ s, ∀ u ∈ 𝓝 x, ∃ v ∈ 𝓝 x, v ⊆ u ∧ IsConnected (v \ s)

variable {s t : Set X}

theorem Thin.dense (h : Thin s) : Dense sᶜ := by
  intro x
  by_cases hx : x ∈ s
  · refine mem_closure_iff_nhds.mpr fun u hu => ?_
    obtain ⟨v,-,sub,⟨y,hy⟩,-⟩ := h x hx u hu
    exact ⟨y, sub hy.1, hy.2⟩
  exact subset_closure hx

theorem Thin.image (h : Thin s) {f : X → Y}
    (ht : IsOpen t) (hst : s ⊆ t) (hf : ContinuousOn f t) (hi : InjOn f t)
    (ho : ∀ x ∈ s, ∀ v ∈ 𝓝 x, f '' v ∈ 𝓝 (f x)) : Thin (f '' s) := by
  rintro _ ⟨x,hx,rfl⟩ u hu
  have hn := ht.mem_nhds (hst hx)
  obtain ⟨v,hv,sub,hc⟩ := h x hx (t ∩ f ⁻¹' u)
    (inter_mem hn ((hf x (hst hx)).continuousAt hn hu))
  have svt := sub.trans inter_subset_left
  refine ⟨f '' v, ho x hx v hv, image_subset_iff.mpr (sub.trans inter_subset_right), ?_⟩
  have e : f '' v \ f '' s = f '' (v \ s) := by
    ext y
    constructor
    · rintro ⟨⟨a,ha,rfl⟩,hn⟩
      exact ⟨a, ⟨ha, fun h => hn (mem_image_of_mem _ h)⟩, rfl⟩
    · rintro ⟨a,⟨ha,hn⟩,rfl⟩
      refine ⟨mem_image_of_mem _ ha, ?_⟩
      rintro ⟨b,hb,e⟩
      exact hn (hi (hst hb) (svt ha) e ▸ hb)
  rw [e]
  exact hc.image _ (hf.mono fun _ h => svt h.1)

theorem Thin.prod [LocallyConnectedSpace Y] (h : Thin s) :
    Thin {p : X × Y | p.1 ∈ s} := by
  rintro ⟨x,y⟩ hx u hu
  obtain ⟨a,ha,b,hb,hab⟩ := mem_nhds_prod_iff.mp hu
  obtain ⟨c,hc,sc,cc⟩ := h x hx a ha
  obtain ⟨d,hd,cd,sd⟩ :=
    locallyConnectedSpace_iff_connected_subsets.mp inferInstance y b hb
  refine ⟨c ×ˢ d, prod_mem_nhds hc hd, (prod_mono sc sd).trans hab, ?_⟩
  rw [show c ×ˢ d \ {p | p.1 ∈ s} = (c \ s) ×ˢ d from Set.ext fun _ =>
    ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩, fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩]
  exact cc.prod ⟨⟨y,mem_of_mem_nhds hd⟩,cd⟩

theorem thin_singleton {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : 1 < Module.rank ℝ E) (x : E) : Thin {x} := by
  rintro y hy u hu
  rcases show y = x from hy with rfl
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp hu
  refine ⟨Metric.ball y r, Metric.ball_mem_nhds y hr, sub, ?_⟩
  let e : OpenPartialHomeomorph E E := OpenPartialHomeomorph.univBall y r
  have es : e.source = univ := OpenPartialHomeomorph.univBall_source ..
  have et : e.target = Metric.ball y r := OpenPartialHomeomorph.univBall_target y hr
  have e0 : e 0 = y := OpenPartialHomeomorph.univBall_apply_zero ..
  have cc : IsConnected (e.source \ {0}) := by
    rw [es, ← compl_eq_univ_sdiff]
    exact isConnected_compl_singleton_of_one_lt_rank h 0
  have cc' := cc.image _ (e.continuousOn.mono sdiff_subset)
  rwa [e.injOn.image_sdiff, e.image_source_eq_target, es, et,
    univ_inter, image_singleton, e0] at cc'

local notation "T" => UnitAddCircle

private theorem torus_local : LocallyConnectedSpace (T × T) := by
  let q : ℝ → T := (↑)
  have qs : Function.Surjective q := QuotientAddGroup.mk'_surjective _
  have qc : Continuous q := AddCircle.continuous_mk' _
  have qo : IsOpenMap q := QuotientAddGroup.isOpenMap_coe
  refine locallyConnectedSpace_iff_connected_subsets.mpr fun y u hu => ?_
  obtain ⟨x,rfl⟩ := qs.prodMap qs y
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp ((qc.prodMap qc).continuousAt hu)
  exact ⟨_, (qo.prodMap qo).image_mem_nhds (Metric.ball_mem_nhds x hr),
    (convex_ball x r).isPreconnected.image _ (qc.prodMap qc).continuousOn,
    image_subset_iff.mpr sub⟩

theorem thin_corner : Thin {p : ℂ × T × T | p.1 = 0} := by
  have := torus_local
  exact (thin_singleton (by simp) 0).prod

theorem thin_arc : Thin {p : (ℝ × T) × (ℝ × T) | p.1.1 = 0 ∧ p.2.1 = 0} := by
  let e := Homeomorph.prodProdProdComm ℝ ℝ T T
  have := torus_local
  have h := (thin_singleton (by simp [rank_prod, one_add_one_eq_two]) (0 : ℝ × ℝ)).prod (Y := T × T)
  have h' := h.image isOpen_univ (subset_univ _) e.continuous.continuousOn
    e.injective.injOn (fun _ _ _ hv => e.isOpenMap.image_mem_nhds hv)
  rw [e.image_eq_preimage_symm] at h'
  refine (congrArg Thin (Set.ext fun p => ?_)).mp h'
  exact Prod.ext_iff

theorem Thin.preconnected_compl [PreconnectedSpace X] (h : Thin s) :
    IsPreconnected sᶜ := by
  refine isPreconnected_closed_iff.mpr fun a b ha hb sub ⟨y,hy⟩ ⟨z,hz⟩ => ?_
  have cov : univ ⊆ closure (sᶜ ∩ a) ∪ closure (sᶜ ∩ b) := by
    rw [← closure_union, ← inter_union_distrib_left, inter_eq_self_of_subset_left sub]
    exact fun x _ => h.dense x
  obtain ⟨x,-,xa,xb⟩ := isPreconnected_closed_iff.mp isPreconnected_univ
    _ _ isClosed_closure isClosed_closure cov
    ⟨y,trivial,subset_closure hy⟩ ⟨z,trivial,subset_closure hz⟩
  by_cases hx : x ∈ s
  · obtain ⟨v,hv,-,hc⟩ := h x hx univ univ_mem
    obtain ⟨p,hvp,hsp,hap⟩ := mem_closure_iff_nhds.mp xa v hv
    obtain ⟨q,hvq,hsq,hbq⟩ := mem_closure_iff_nhds.mp xb v hv
    obtain ⟨w, hw, hw'⟩ := isPreconnected_closed_iff.mp hc.2 _ _ ha hb (fun _ h => sub h.2)
      ⟨p,⟨hvp,hsp⟩,hap⟩ ⟨q,⟨hvq,hsq⟩,hbq⟩
    exact ⟨w,hw.2,hw'⟩
  exact ⟨x,hx,closure_minimal inter_subset_right ha xa,closure_minimal inter_subset_right hb xb⟩

private theorem thin_union_aux (h : Thin s) (ct : IsClosed t) (hd : Disjoint s t)
    (x : X) (hx : x ∈ s) (u : Set X) (hu : u ∈ 𝓝 x) :
    ∃ v ∈ 𝓝 x, v ⊆ u ∧ IsConnected (v \ (s ∪ t)) := by
  obtain ⟨v,hv,sub,hc⟩ := h x hx (u ∩ tᶜ)
    (inter_mem hu (ct.isOpen_compl.mem_nhds (hd.notMem_of_mem_left hx)))
  have e : v \ (s ∪ t) = v \ s :=
    Set.ext fun _ => ⟨fun h => ⟨h.1, fun m => h.2 (.inl m)⟩,
      fun h => ⟨h.1, fun m => m.elim h.2 (sub h.1).2⟩⟩
  exact ⟨v,hv,sub.trans inter_subset_left,e.symm ▸ hc⟩

theorem Thin.union (h : Thin s) (h' : Thin t)
    (cs : IsClosed s) (ct : IsClosed t) (hd : Disjoint s t) : Thin (s ∪ t) := by
  rintro x (hx|hx)
  · exact thin_union_aux h ct hd x hx
  · rw [union_comm]
    exact thin_union_aux h' cs hd.symm x hx

open Yamabe.Manifolds

variable [Space X] [Space Y] {Z : Type} [TopologicalSpace Z] [Space Z]
  {S : TorusSurgery X Z} {mark : X ≃ Y}

/- Local helpers so as to need only the definition of LocalDiffeomorphismAt here. -/
theorem localDiffeomorphismAt_continuous {f : X → Y} {x : X} (h : LocalDiffeomorphismAt ⊤ f x) :
    ContinuousAt f x := by
  obtain ⟨_,h⟩ := h
  exact h.smoothAt.continuousAt

theorem localDiffeomorphismAt_image_mem {f : X → Y} {x : X} (h : LocalDiffeomorphismAt ⊤ f x)
    (hs : s ∈ 𝓝 x) :
    f '' s ∈ 𝓝 (f x) := by
  obtain ⟨g,h⟩ := h
  have ht : Tendsto g (𝓝 (f x)) (𝓝 x) := by
    simpa only [h.left.self_of_nhds] using h.inv_smoothAt.continuousAt.tendsto
  filter_upwards [ht hs, h.right] with y hy he using ⟨_,hy,he⟩

theorem SurgeryConditions.tube_continuous (h : S.SurgeryConditions) : ContinuousOn S.tube S.zone :=
  fun z hz => (localDiffeomorphismAt_continuous (h.tube_localDiffeomorphismAt z hz)).continuousWithinAt

theorem SurgeryConditions.core_compact (h : S.SurgeryConditions) : IsCompact S.core :=
  h.axis_compact.image_of_continuousOn (h.tube_continuous.mono h.axis_sub)

theorem SurgeryConditions.core_thin (h : S.SurgeryConditions) (ha : Thin S.axis) : Thin S.core :=
  ha.image h.zone_open h.axis_sub h.tube_continuous h.tube_injective
    (fun z hz _ => localDiffeomorphismAt_image_mem (h.tube_localDiffeomorphismAt z (h.axis_sub hz)))

theorem IsSurgeryMarking.new_continuous (d : S.IsSurgeryMarking mark) : ContinuousOn (mark ∘ S.tube ∘ S.twist) S.zone :=
  fun z hz => (localDiffeomorphismAt_continuous (d.new_localDiffeomorphismAt z hz)).continuousWithinAt

omit [TopologicalSpace Y] [Space Y] in
theorem SurgeryConditions.mark_core (h : S.SurgeryConditions) (mark : X ≃ Y) :
    mark '' S.core = (mark ∘ S.tube ∘ S.twist) '' S.axis := by
  rw [image_comp, image_comp, h.twist_axis.image_eq]
  rfl

omit [TopologicalSpace Y] [Space Y] in
theorem SurgeryConditions.new_injective (h : S.SurgeryConditions) (mark : X ≃ Y) :
    InjOn (mark ∘ S.tube ∘ S.twist) S.zone :=
  fun _ hx _ hy e => h.twist_bij.injOn hx hy
    (h.tube_injective (h.twist_bij.mapsTo hx) (h.twist_bij.mapsTo hy) (mark.injective e))

theorem IsSurgeryMarking.core_compact (d : S.IsSurgeryMarking mark) (h : S.SurgeryConditions) : IsCompact
    (mark '' S.core) := by
  rw [h.mark_core]
  exact h.axis_compact.image_of_continuousOn (d.new_continuous.mono h.axis_sub)

theorem IsSurgeryMarking.core_thin (d : S.IsSurgeryMarking mark) (h : S.SurgeryConditions) (ha : Thin S.axis) :
    Thin (mark '' S.core) := by
  rw [h.mark_core]
  exact ha.image h.zone_open h.axis_sub d.new_continuous (h.new_injective mark)
    (fun z hz _ => localDiffeomorphismAt_image_mem (d.new_localDiffeomorphismAt z (h.axis_sub hz)))

theorem IsSurgeryMarking.connectedSpace (d : S.IsSurgeryMarking mark) (h : S.SurgeryConditions) (ha : Thin S.axis)
    [ConnectedSpace X] : ConnectedSpace Y := by
  have hc := (h.core_thin ha).preconnected_compl.image mark
    (fun x hx => (localDiffeomorphismAt_continuous (d.mark_localDiffeomorphismAt x hx)).continuousWithinAt)
  have hc' := hc.closure
  rw [mark.image_compl, (d.core_thin h ha).dense.closure_eq] at hc'
  exact { isPreconnected_univ := hc'
          toNonempty := ⟨mark (Classical.arbitrary X)⟩ }

end Yamabe.Surgery.TorusSurgery

end

end OAI
