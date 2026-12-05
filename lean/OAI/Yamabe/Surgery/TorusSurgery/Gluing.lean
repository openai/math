module

public import OAI.Yamabe.Surgery.TorusSurgery.OperationConnected

namespace OAI

/-!
# Two-chart gluing

Gluing the topology from charts. Each chart maps out of an open subset of X.
For convenience the maps are extended as set-theoretic bijections on all X.
-/

@[expose] public section
open Yamabe.Manifolds Set Filter
open scoped Topology

namespace Yamabe.Surgery.TorusSurgery.Gluing

structure TwoChartAtlas (X Y : Type) [TopologicalSpace X] [Space X] where
  domain : Bool → Set X
  chartEquiv : Bool → (X ≃ Y)
  isOpen_domain : ∀ i, IsOpen (domain i)
  cover : ∀ y, ∃ i, (chartEquiv i).symm y ∈ domain i
  compat : ∀ i j x, x ∈ domain i → (chartEquiv j).symm (chartEquiv i x) ∈ domain j →
    LocalDiffeomorphismAt ⊤ ((chartEquiv j).symm ∘ chartEquiv i) x

namespace TwoChartAtlas

variable {X Y : Type} [TopologicalSpace X] [Space X] (g : TwoChartAtlas X Y)

@[implicit_reducible] def top : TopologicalSpace Y where
  IsOpen s := ∀ i, ∀ x ∈ g.domain i, g.chartEquiv i x ∈ s → (g.chartEquiv i) ⁻¹' s ∈ 𝓝 x
  isOpen_univ := fun _ _ _ _ => univ_mem
  isOpen_inter _ _ h k i x hx hs := inter_mem (h i x hx hs.1) (k i x hx hs.2)
  isOpen_sUnion _ h i x hx hs := by
    obtain ⟨u,hu,hy⟩ := hs
    exact mem_of_superset (h _ hu i x hx hy)
      (preimage_mono (subset_sUnion_of_mem hu))

def target (i : Bool) : Set Y := (g.chartEquiv i).symm ⁻¹' g.domain i

structure ChartCompatibility [TopologicalSpace Y] : Prop where
  ot : ∀ i, IsOpen (g.target i)
  cont : ∀ i, ContinuousOn (g.chartEquiv i) (g.domain i)
  symm : ∀ i, ContinuousOn (g.chartEquiv i).symm (g.target i)

theorem ok_top : letI := g.top; g.ChartCompatibility := by
  let := g.top
  have op (i : Bool) {s : Set X} (hs : IsOpen s) (sub : s ⊆ g.domain i) :
      IsOpen ((g.chartEquiv i).symm ⁻¹' s) := by
    intro j x hx hm
    exact localDiffeomorphismAt_continuous (g.compat j i x hx (sub hm)) (hs.mem_nhds hm)
  refine ⟨fun i => op i (g.isOpen_domain i) Subset.rfl, fun i x hx => ContinuousAt.continuousWithinAt ?_,
    fun i y hy => ContinuousAt.continuousWithinAt ?_⟩
  · intro s hs
    obtain ⟨t,ts,ot,ht⟩ := mem_nhds_iff.mp hs
    exact mem_of_superset (ot i x hx ht) (preimage_mono ts)
  · intro s hs
    obtain ⟨t,ts,ot,ht⟩ := mem_nhds_iff.mp (inter_mem hs ((g.isOpen_domain i).mem_nhds hy))
    exact mem_of_superset ((op i ot (ts.trans inter_subset_right)).mem_nhds ht)
      (preimage_mono (ts.trans inter_subset_left))

theorem second [TopologicalSpace Y] [SecondCountableTopology X] (h : g.ChartCompatibility) :
    SecondCountableTopology Y := by
  have (i : Bool) : SecondCountableTopology (g.target i) := by
    have maps : MapsTo (g.chartEquiv i) (g.domain i) (g.target i) := by
      intro x hx
      change (g.chartEquiv i).symm (g.chartEquiv i x) ∈ g.domain i
      rwa [Equiv.symm_apply_apply]
    let e : g.target i ≃ₜ g.domain i := {
      toFun := MapsTo.restrict _ _ _ (fun _ h => h)
      invFun := MapsTo.restrict _ _ _ maps
      left_inv _ := Subtype.ext (Equiv.apply_symm_apply ..)
      right_inv _ := Subtype.ext (Equiv.symm_apply_apply ..)
      continuous_toFun := (h.symm i).mapsToRestrict _
      continuous_invFun := (h.cont i).mapsToRestrict _
    }
    exact e.isEmbedding.secondCountableTopology
  exact TopologicalSpace.secondCountableTopology_of_countable_cover h.ot
    (eq_univ_of_forall (fun y => mem_iUnion.mpr (g.cover y)))

end TwoChartAtlas

variable {X Z Y : Type}
  [TopologicalSpace X] [Space X] [TopologicalSpace Z] [Space Z]
  [TopologicalSpace Y] [Space Y]
  {S : TorusSurgery X Z} {m : X ≃ Y}

theorem tube_open (h : S.SurgeryConditions) {s : Set Z} (ho : IsOpen s) (sub : s ⊆ S.zone) :
    IsOpen (S.tube '' s) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z,hz,rfl⟩
  exact localDiffeomorphismAt_image_mem (h.tube_localDiffeomorphismAt _ (sub hz)) (ho.mem_nhds hz)

/-- Compactness uses the stable compact neighborhood. -/
theorem compact [CompactSpace X] (h : S.SurgeryConditions) (d : S.IsSurgeryMarking m) : CompactSpace Y := by
  obtain ⟨k,sub,hk,ax,b⟩ := h.stable
  let s := S.tube '' interior k
  have os := tube_open h isOpen_interior (interior_subset.trans sub)
  have core : S.core ⊆ s := image_mono ax
  have a : IsCompact (m '' sᶜ) :=
    os.isClosed_compl.isCompact.image_of_continuousOn fun x hx =>
      (localDiffeomorphismAt_continuous (d.mark_localDiffeomorphismAt x (mt (@core x) hx))).continuousWithinAt
  have c : IsCompact (m '' (S.tube '' k)) := by
    have c := hk.image_of_continuousOn (d.new_continuous.mono sub)
    rwa [image_comp,image_comp,b.image_eq] at c
  have u : (m '' sᶜ) ∪ (m '' (S.tube '' k)) = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨x,rfl⟩ := m.surjective y
    by_cases hx : x ∈ s
    · exact .inr (mem_image_of_mem _ (image_mono interior_subset hx))
    · exact .inl ⟨x,hx,rfl⟩
  exact ⟨u ▸ a.union c⟩

private def sep (x y : Y) := ∃ a ∈ 𝓝 x, ∃ b ∈ 𝓝 y, Disjoint a b

private theorem sep_of_chart [T2Space X] {f : X → Y} {s : Set X}
    (os : IsOpen s) (hf : ∀ x ∈ s, LocalDiffeomorphismAt ⊤ f x) (hi : InjOn f s)
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) (ne : f x ≠ f y) : sep (f x) (f y) := by
  obtain ⟨u,v,ou,ov,xu,yv,disj⟩ := t2_separation (show x ≠ y from fun e => ne (congrArg f e))
  refine ⟨_,localDiffeomorphismAt_image_mem (hf x hx) (inter_mem (ou.mem_nhds xu) (os.mem_nhds hx)),
    _,localDiffeomorphismAt_image_mem (hf y hy) (inter_mem (ov.mem_nhds yv) (os.mem_nhds hy)), ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,e⟩
  cases hi hb.2 ha.2 e
  exact disj.notMem_of_mem_left ha.1 hb.1

private theorem sep_core [T2Space X] [T2Space Z] (h : S.SurgeryConditions) (d : S.IsSurgeryMarking m)
    {x y : X} (hx : x ∈ S.core) (ne : m x ≠ m y) : sep (m x) (m y) := by
  let f := m ∘ S.tube ∘ S.twist
  have a : m x ∈ f '' S.axis := (h.mark_core m) ▸ mem_image_of_mem m hx
  obtain ⟨z,hz,ez⟩ := a
  rw [← ez] at ne ⊢

  obtain ⟨k,sub,hk,ax,b⟩ := h.stable
  have e : f '' k = m '' (S.tube '' k) := by rw [image_comp,image_comp,b.image_eq]
  by_cases hy : y ∈ S.tube '' k
  · obtain ⟨w,hw,ew⟩ : m y ∈ f '' k := e.symm ▸ mem_image_of_mem m hy
    rw [← ew] at ne ⊢
    exact sep_of_chart h.zone_open d.new_localDiffeomorphismAt (h.new_injective m) (h.axis_sub hz) (sub hw) ne
  · have yc : y ∉ S.core := fun h => hy (image_mono (ax.trans interior_subset) h)
    have a : f '' k ∈ 𝓝 (f z) :=
      localDiffeomorphismAt_image_mem (d.new_localDiffeomorphismAt z (h.axis_sub hz)) (mem_interior_iff_mem_nhds.mp (ax hz))
    have c := (hk.image_of_continuousOn (h.tube_continuous.mono sub)).isClosed
    rw [e] at a
    exact ⟨_, a, _, localDiffeomorphismAt_image_mem (d.mark_localDiffeomorphismAt y yc) (c.isOpen_compl.mem_nhds hy),
      by rw [m.image_compl]; exact disjoint_compl_right⟩

theorem t2 [T2Space X] [T2Space Z] (h : S.SurgeryConditions) (d : S.IsSurgeryMarking m) : T2Space Y := by
  apply t2Space_iff_nhds.mpr
  intro a b ne
  obtain ⟨x,rfl⟩ := m.surjective a
  obtain ⟨y,rfl⟩ := m.surjective b
  by_cases hx : x ∈ S.core
  · exact sep_core h d hx ne
  by_cases hy : y ∈ S.core
  · obtain ⟨u,hu,v,hv,disj⟩ := sep_core h d hy ne.symm
    exact ⟨v,hv,u,hu,disj.symm⟩
  exact sep_of_chart h.core_compact.isClosed.isOpen_compl d.mark_localDiffeomorphismAt m.injective.injOn hx hy ne

theorem exists_perm (h : S.SurgeryConditions) :
    ∃ b : Equiv.Perm X, ∀ z ∈ S.zone, b (S.tube z) = S.tube (S.twist z) := by
  classical
  let s := S.tube '' S.zone
  have hb : BijOn S.tube S.zone s :=
    ⟨fun _ hz => mem_image_of_mem _ hz, h.tube_injective, Subset.rfl⟩
  let e := hb.equiv _
  let t := h.twist_bij.equiv _
  let u : Equiv.Perm s := e.symm.trans (t.trans e)
  refine ⟨Equiv.Perm.ofSubtype u, fun z hz => ?_⟩
  change Equiv.Perm.ofSubtype u (e ⟨z,hz⟩).val = _
  rw [Equiv.Perm.ofSubtype_apply_coe]
  change (e (t (e.symm (e ⟨z,hz⟩)))).val = _
  rw [Equiv.symm_apply_apply]
  rfl

end Yamabe.Surgery.TorusSurgery.Gluing

end

end OAI
