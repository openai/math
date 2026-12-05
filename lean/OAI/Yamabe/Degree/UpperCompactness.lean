module

public import Mathlib.Topology.Separation.Hausdorff
public import OAI.Yamabe.Degree.IsolatedClusters

namespace OAI

/-! Upper compactness of moving solution sets. -/

public section

open Set Filter Topology

namespace Yamabe.Degree

variable {P Q X Y Z : Type*} [TopologicalSpace P] [TopologicalSpace Q]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {p : P} {k : P → Set X}

namespace UpperCompact

theorem const {K : Set X} (p : P) (h : IsCompact K) :
    UpperCompact (fun _ => K) p :=
  ⟨h, fun _ _ hs => Eventually.of_forall fun _ => hs⟩

theorem congr {k' : P → Set X} (h : UpperCompact k p)
    (he : k =ᶠ[𝓝 p] k') : UpperCompact k' p := by
  refine ⟨he.self_of_nhds ▸ h.1, fun U ho hs => ?_⟩
  rw [← he.self_of_nhds] at hs
  filter_upwards [he, h.2 U ho hs] with q hq hq'
  rwa [← hq]

theorem comp {q : Q} {g : Q → P} (h : UpperCompact k (g q)) (hg : ContinuousAt g q) :
    UpperCompact (fun r => k (g r)) q :=
  ⟨h.1, fun U ho hs => hg.eventually (h.2 U ho hs)⟩

/-- From local data along one compact fiber to a neighborhood of the fiber. -/
theorem eventually_forall {r : P → X → Prop} (h : UpperCompact k p)
    (hr : ∀ x ∈ k p, ∀ᶠ w in 𝓝 (p,x), r w.1 w.2) :
    ∀ᶠ q in 𝓝 p, ∀ x ∈ k q, r q x := by
  let W := interior {w : P × X | r w.1 w.2}
  have hin : {p} ×ˢ k p ⊆ W := by
    rintro ⟨q,x⟩ ⟨hq,hx⟩
    obtain rfl := mem_singleton_iff.mp hq
    exact mem_interior_iff_mem_nhds.mpr (hr x hx)
  obtain ⟨u,v,hu,hv,hp,hk,hsub⟩ :=
    generalized_tube_lemma isCompact_singleton h.1 isOpen_interior hin
  filter_upwards [hu.mem_nhds (hp (mem_singleton p)), h.2 v hv hk] with q hq hq'
  intro x hx
  exact (interior_subset (hsub (show (q,x) ∈ u ×ˢ v from ⟨hq,hq' hx⟩)) : (q,x) ∈ {w : P × X | r w.1 w.2})

theorem image {f : P → X → Y} (h : UpperCompact k p)
    (hf : ∀ x ∈ k p, ContinuousAt (fun w : P × X => f w.1 w.2) (p,x)) :
    UpperCompact (fun q => f q '' k q) p := by
  have hc : ContinuousOn (f p) (k p) := by
    intro x hx
    exact ((hf x hx).comp (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
  refine ⟨h.1.image_of_continuousOn hc, fun U ho hs => ?_⟩
  have hs' := h.eventually_forall (r := fun q x => f q x ∈ U)
    (fun x hx => (hf x hx).eventually (ho.mem_nhds (hs ⟨x,hx,rfl⟩)))
  exact hs'.mono fun _ hx => image_subset_iff.mpr hx

/-- Closed conditions near the compact fiber cut out upper compact subfamilies.
The hypothesis says non-membership is open at all relevant points. -/
theorem inter {s : P → Set X} (h : UpperCompact k p)
    (hs : ∀ x ∈ k p, x ∉ s p → ∀ᶠ w in 𝓝 (p,x), w.2 ∉ s w.1) :
    UpperCompact (fun q => k q ∩ s q) p := by
  have hs' : k p ∩ s p = k p ∩ closure (s p) := by
    apply Subset.antisymm (inter_subset_inter_right _ subset_closure)
    rintro x ⟨hx,hx'⟩
    refine ⟨hx,?_⟩
    by_contra hn
    apply mem_closure_iff_frequently.mp hx'
    exact (continuousAt_const.prodMk_nhds continuousAt_id).eventually (hs x hx hn)
  refine ⟨(hs' ▸ h.1.inter_right isClosed_closure : IsCompact (k p ∩ s p)), fun U ho hsu => ?_⟩
  have hb : ∀ᶠ q in 𝓝 p, ∀ x ∈ k q, x ∈ s q → x ∈ U := by
    apply h.eventually_forall
    intro x hx
    by_cases hxs : x ∈ s p
    · filter_upwards [continuousAt_snd.eventually (ho.mem_nhds (hsu ⟨hx,hxs⟩))]
      exact fun _ h' _ => h'
    · filter_upwards [hs x hx hxs]
      exact fun _ h' h'' => (h' h'').elim
  filter_upwards [hb] with q hq
  exact fun x hx => hq x hx.1 hx.2

theorem union {k' : P → Set X} (h : UpperCompact k p) (h' : UpperCompact k' p) :
    UpperCompact (fun q => k q ∪ k' q) p := by
  refine ⟨h.1.union h'.1, fun U ho hs => ?_⟩
  obtain ⟨ha,hb⟩ := union_subset_iff.mp hs
  filter_upwards [h.2 U ho ha,h'.2 U ho hb] with q hq hq'
  exact union_subset hq hq'

theorem biUnion_finset {ι : Type*} (t : Finset ι) {k : ι → P → Set X}
    (hk : ∀ i ∈ t, UpperCompact (k i) p) :
    UpperCompact (fun q => ⋃ i ∈ t, k i q) p := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty]
    exact const p isCompact_empty
  | @insert i t _ ih =>
    simpa only [Finset.set_biUnion_insert] using
      union (hk i (Finset.mem_insert_self _ _)) (ih (fun j hj => hk j (Finset.mem_insert_of_mem hj)))

/-- The total space over a compact set is compact. -/
theorem compact_biUnion {K : Set P} (hK : IsCompact K) (h : ∀ q ∈ K, UpperCompact k q) :
    IsCompact (⋃ q ∈ K, k q) := by
  classical
  rw [isCompact_iff_finite_subcover]
  intro ι U ho hs
  let V (t : Finset ι) := interior {q | k q ⊆ ⋃ i ∈ t, U i}
  have hsK : K ⊆ ⋃ t, V t := by
    intro q hq
    obtain ⟨t,ht⟩ := (h q hq).1.elim_finite_subcover U ho
      ((subset_biUnion_of_mem hq).trans hs)
    refine mem_iUnion.mpr ⟨t,mem_interior_iff_mem_nhds.mpr ?_⟩
    exact (h q hq).2 _ (isOpen_iUnion fun i => isOpen_iUnion fun _ => ho i) ht
  have hm : Monotone V := by
    intro s t hst
    apply interior_mono
    intro q hq
    exact Subset.trans hq (iUnion_mono fun _ => iUnion_mono' fun hi => ⟨hst hi,Subset.rfl⟩)
  obtain ⟨t,ht⟩ := hK.elim_directed_cover V (fun _ => isOpen_interior) hsK hm.directed_le
  exact ⟨t,iUnion₂_subset fun _ hq => interior_subset (ht hq)⟩

theorem bind {g : X → Set Y} (h : UpperCompact k p) (hg : ∀ x ∈ k p, UpperCompact g x) :
    UpperCompact (fun q => ⋃ x ∈ k q, g x) p := by
  refine ⟨compact_biUnion h.1 hg,fun U ho hs => ?_⟩
  have hs' : k p ⊆ interior {x | g x ⊆ U} := by
    intro x hx
    exact mem_interior_iff_mem_nhds.mpr ((hg x hx).2 U ho ((subset_biUnion_of_mem hx).trans hs))
  filter_upwards [h.2 _ isOpen_interior hs'] with q hq
  exact iUnion₂_subset fun _ hx => interior_subset (hq hx)

theorem compact_graph {K : Set P} (hK : IsCompact K) (h : ∀ q ∈ K, UpperCompact k q) :
    IsCompact {w : P × X | w.1 ∈ K ∧ w.2 ∈ k w.1} := by
  have hi : ∀ q ∈ K, UpperCompact (fun r => Prod.mk r '' k r) q :=
    fun q hq => (h q hq).image (fun _ _ => continuousAt_id)
  convert compact_biUnion hK hi using 1
  ext ⟨q,x⟩
  simp [and_comm]

section

theorem fiber {k : P → Set (X × Y)} [T2Space X]
    (h : UpperCompact k p) {f : P → X} (hf : ContinuousAt f p) :
    UpperCompact (fun q => {y | (f q,y) ∈ k q}) p := by
  let s (q : P) := {a : X × Y | f q = a.1}
  have hcut : UpperCompact (fun q => k q ∩ s q) p :=
    h.inter fun a _ hn => (ContinuousAt.ne_iff_eventually_ne
      (show ContinuousAt (fun w : P × X × Y => f w.1) (p,a) from hf.comp continuousAt_fst)
      continuousAt_snd.fst).mp hn
  convert hcut.image (f := fun _ => Prod.snd) (fun _ _ => continuousAt_snd.snd) using 1
  ext q y
  simp [s]

theorem of_compact_graph [T2Space P]
    (hc : IsCompact {w : P × X | w.2 ∈ k w.1}) (p : P) :
    UpperCompact k p :=
  (const p hc).fiber continuousAt_id

/-- A point outside the compact fiber stays outside nearby. -/
theorem nhds_notMem [T2Space X] (h : UpperCompact k p) {x : X} (hx : x ∉ k p) :
    ∀ᶠ w in 𝓝 (p,x), w.2 ∉ k w.1 := by
  have h' : UpperCompact (fun w : P × X => k w.1) (p,x) :=
    h.comp continuousAt_fst
  have hneq : ∀ᶠ w in 𝓝 (p,x), ∀ y ∈ k w.1, w.2 ≠ y := by
    apply h'.eventually_forall
    intro y hy
    exact (ContinuousAt.ne_iff_eventually_ne continuousAt_fst.snd continuousAt_snd).mp
      (show x ≠ y from fun e => hx (e.symm ▸ hy))
  filter_upwards [hneq] with w hw using fun he => hw _ he rfl

end

end UpperCompact
end Yamabe.Degree

end

end OAI
