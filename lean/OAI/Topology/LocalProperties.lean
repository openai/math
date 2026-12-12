import Mathlib.Topology.Separation.Regular

/-!
# Local conditions on compact sets

A condition that holds locally near a compact set can be made uniform in a parameter.
For a continuous map to a Hausdorff space, local conditions near one fibre extend
to nearby fibres. We also record gluing and support lemmas for maps.
-/

open Set Function Filter TopologicalSpace
open scoped Topology

namespace OAI.Topology

variable {X Y Z S : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {K : Set X}

namespace Compactness

lemma eventually_forall_of_prod_nhdsWithin {m : Filter S} {p : S → X → Prop}
    (hK : IsCompact K) (h : ∀ x ∈ K, ∀ᶠ z in m ×ˢ 𝓝[K] x, p z.1 z.2) :
    ∀ᶠ t in m, ∀ x ∈ K, p t x := by
  choose P hP Q hQ hPQ using fun x hx => eventually_prod_iff.mp (h x hx)
  obtain ⟨A, hA⟩ := hK.elim_nhdsWithin_subcover' (fun x hx => {y | Q x hx y}) hQ
  filter_upwards [(eventually_all_finset A (p := fun b => P b.val b.prop)).2
    (fun b _ => hP b.val b.prop)] with t ht
  intro x hx
  obtain ⟨b, hb, hx⟩ := mem_iUnion₂.mp (hA hx)
  exact hPQ b.val b.prop (ht b hb) hx

lemma eventually_nhdsSet_of_prod_nhds {y : Y} {q : Y → X → Prop}
    (hK : IsCompact K) (h : ∀ x ∈ K, ∀ᶠ z in 𝓝 (y, x), q z.1 z.2) :
    ∀ᶠ v in 𝓝 y, ∀ᶠ z in 𝓝ˢ K, q v z := by
  have hu : ∀ᶠ z in 𝓝 y ×ˢ 𝓝ˢ K, q z.1 z.2 := by
    rw [← nhdsSet_singleton, ← isCompact_singleton.nhdsSet_prod_eq hK]
    apply eventually_nhdsSet_iff_forall.mpr
    rintro ⟨v, x⟩ ⟨rfl, hx⟩
    exact h x hx
  exact hu.curry

lemma eventually_forall_of_prod_nhds {y : Y} {q : Y → X → Prop}
    (hK : IsCompact K) (h : ∀ x ∈ K, ∀ᶠ z in 𝓝 (y, x), q z.1 z.2) :
    ∀ᶠ v in 𝓝 y, ∀ x ∈ K, q v x :=
  (eventually_nhdsSet_of_prod_nhds hK h).mono fun _ hv => hv.self_of_nhdsSet

lemma exists_compact_nhdsSet [LocallyCompactSpace X] [RegularSpace X] {p : X → Prop}
    (hK : IsCompact K) (h : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, p y) :
    ∃ L, IsCompact L ∧ L ∈ 𝓝ˢ K ∧ ∀ x ∈ L, p x := by
  obtain ⟨L, ⟨hL, hcomp, _⟩, hp⟩ :=
    hK.nhdsSet_basis_isCompact_isClosed.mem_iff.mp (eventually_nhdsSet_iff_forall.mpr h)
  exact ⟨L, hcomp, hL, hp⟩

lemma eventually_forall_fiber [T2Space Y] {f : X → Y} {y : Y} {p : X → Prop}
    (hK : IsCompact K) (hf : ContinuousOn f K)
    (h : ∀ x ∈ K, f x = y → ∀ᶠ w in 𝓝[K] x, p w) :
    ∀ᶠ z in 𝓝 y, ∀ x ∈ K, f x = z → p x := by
  let U := {x | x ∈ K → p x}
  have hy : y ∉ f '' (K \ interior U) := by
    rintro ⟨x, ⟨hx, hn⟩, hxy⟩
    exact hn (mem_interior_iff_mem_nhds.mpr (eventually_nhdsWithin_iff.mp (h x hx hxy)))
  have hc := (hK.diff (isOpen_interior (s := U))).image_of_continuousOn (hf.mono sdiff_subset)
  filter_upwards [hc.isClosed.compl_mem_nhds hy] with z hz
  intro x hx hxz
  have hm : x ∈ interior U := by_contra fun hn => hz ⟨x, ⟨hx, hn⟩, hxz⟩
  exact interior_subset hm hx

lemma finite_of_locally_isolated {p : X → Prop} (hK : IsCompact K)
    (h : ∀ x ∈ K, ∀ᶠ w in 𝓝[K] x, p w → w = x) : {x ∈ K | p x}.Finite := by
  refine hK.induction_on (p := fun L => {x ∈ L | p x}.Finite) (by simp)
    (fun _ _ h hfin => hfin.subset (fun _ hx => ⟨h hx.1, hx.2⟩)) ?_ ?_
  · intro s t hs ht
    refine (hs.union ht).subset ?_
    rintro x ⟨hx | hx, hp⟩
    · exact Or.inl ⟨hx, hp⟩
    · exact Or.inr ⟨hx, hp⟩
  · intro x hx
    exact ⟨_, h x hx, (finite_singleton x).subset (fun _ hw => hw.1 hw.2)⟩

end Compactness

lemma Continuity.continuousOn_union_prod {I J : Set Z} {f : Z × X → Y}
    (hi : ContinuousOn f (I ×ˢ K)) (hj : ContinuousOn f (J ×ˢ K))
    (hI : IsClosed I) (hJ : IsClosed J) : ContinuousOn f ((I ∪ J) ×ˢ K) := by
  have aux {L : Set Z} (hf : ContinuousOn f (L ×ˢ K)) (hL : IsClosed L)
      (p : Z × X) (hp : p.2 ∈ K) : ContinuousWithinAt f (L ×ˢ K) p := by
    by_cases h : p.1 ∈ L
    · exact hf p ⟨h, hp⟩
    apply continuousWithinAt_of_notMem_closure
    rw [closure_prod_eq, hL.closure_eq]
    exact fun hx => h hx.1
  rintro p ⟨_, hp⟩
  rw [Set.union_prod]
  exact (aux hi hI p hp).union (aux hj hJ p hp)

lemma mapsTo_of_injective_eqOn_compl {U : Set S} {f : S → S}
    (hf : Injective f) (h : ∀ x ∉ U, f x = x) : MapsTo f U U := by
  intro x hx
  by_contra hn
  exact hn (hf (h _ hn).symm ▸ hx)

end OAI.Topology
