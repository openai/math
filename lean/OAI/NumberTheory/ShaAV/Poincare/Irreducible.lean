module

public import Mathlib.Topology.NoetherianSpace
public import Mathlib.GroupTheory.Index

/-!
# Irreducible components of Noetherian groups

In an abelian group with a Noetherian topology such that subtraction is separately
continuous, any closed subgroup has an irreducible closed subgroup of finite index.

See `SAV.exists_irreducible_finite_relIndex`.
-/

public section

open Set TopologicalSpace

namespace SAV

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Separate continuity suffices for the image of an irreducible rectangle to be irreducible.
For two opens meeting it, first find one slice meeting both opens. -/
lemma isIrreducible_image2 {s : Set X} {t : Set Y}
    (hs : IsIrreducible s) (ht : IsIrreducible t) (f : X → Y → Z)
    (hf : ∀ x, Continuous (f x)) (hf' : ∀ y, Continuous (f · y)) :
    IsIrreducible (image2 f s t) := by
  refine ⟨hs.1.image2 ht.1, ?_⟩
  rintro u v hu hv ⟨_, ⟨x, hx, y, hy, rfl⟩, hxu⟩ ⟨_, ⟨x', hx', y', hy', rfl⟩, hxv⟩
  obtain ⟨a, ha, hau, hav⟩ := hs.2 _ _ (hu.preimage (hf' y)) (hv.preimage (hf' y'))
    ⟨x, hx, hxu⟩ ⟨x', hx', hxv⟩
  obtain ⟨b, hb, hbu, hbv⟩ := ht.2 _ _ (hu.preimage (hf a)) (hv.preimage (hf a))
    ⟨y, hy, hau⟩ ⟨y', hy', hav⟩
  exact ⟨_, ⟨a, ha, b, hb, rfl⟩, hbu, hbv⟩

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G]

lemma sub_mem_irreducibleComponent_zero
    (hc : ∀ x : G, Continuous (x - ·)) (hc' : ∀ y : G, Continuous (· - y))
    {s : Set G} (hs : IsIrreducible s) {x y : G} (hx : x ∈ s) (hy : y ∈ s) :
    x - y ∈ irreducibleComponent (0 : G) := by
  -- C − (s − x) is irreducible and contains C, so equals C.
  have h := isIrreducible_image2 (isIrreducible_irreducibleComponent (x := (0 : G)))
    (hs.image _ (hc' x).continuousOn) _ hc hc'
  rw [← eq_irreducibleComponent h.2 (fun z hz ↦ ⟨z, hz, _, ⟨x, hx, rfl⟩, by simp⟩)]
  exact ⟨0, mem_irreducibleComponent, _, ⟨y, hy, rfl⟩, by simp⟩

lemma exists_irreducible_finite_index [NoetherianSpace G]
    (hc : ∀ x : G, Continuous (x - ·)) (hc' : ∀ y : G, Continuous (· - y)) :
    ∃ K : AddSubgroup G, IsClosed (K : Set G) ∧ IsIrreducible (K : Set G) ∧ K.index ≠ 0 := by
  -- The irreducible component through zero is a subgroup.
  let C := irreducibleComponent (0 : G)
  have hC : IsIrreducible C := isIrreducible_irreducibleComponent
  have hn {x} (hx : x ∈ C) : -x ∈ C := by
    rw [← zero_sub]
    exact sub_mem_irreducibleComponent_zero hc hc' hC mem_irreducibleComponent hx
  let K : AddSubgroup G :=
    { carrier := C
      zero_mem' := mem_irreducibleComponent
      neg_mem' := hn
      add_mem' := fun hx hy ↦ by
        rw [← sub_neg_eq_add]
        exact sub_mem_irreducibleComponent_zero hc hc' hC hx (hn hy) }
  refine ⟨K, isClosed_irreducibleComponent, hC, ?_⟩
  -- Distinct cosets determine distinct irreducible components.
  let f : G ⧸ K → irreducibleComponents G :=
    fun q ↦ ⟨_, irreducibleComponent_mem_irreducibleComponents q.out⟩
  have hf : Function.Injective f := by
    intro p q hpq
    have e : irreducibleComponent p.out = irreducibleComponent q.out :=
      congrArg Subtype.val hpq
    rw [← p.out_eq, ← q.out_eq]
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    exact sub_mem_irreducibleComponent_zero hc hc' isIrreducible_irreducibleComponent
      mem_irreducibleComponent (e.symm ▸ mem_irreducibleComponent)
  have : Finite (irreducibleComponents G) := NoetherianSpace.finite_irreducibleComponents
  have : Finite (G ⧸ K) := Finite.of_injective f hf
  exact Nat.card_pos.ne'

/-- In an abelian group with a Noetherian topology and separately continuous subtraction,
any closed subgroup has an irreducible closed subgroup of finite index. -/
lemma exists_irreducible_finite_relIndex [NoetherianSpace G]
    (hc : ∀ x : G, Continuous (x - ·)) (hc' : ∀ y : G, Continuous (· - y))
    (H : AddSubgroup G) (hH : IsClosed (H : Set G)) :
    ∃ K : AddSubgroup G, K ≤ H ∧ IsClosed (K : Set G) ∧ IsIrreducible (K : Set G) ∧
      K.relIndex H ≠ 0 := by
  have : NoetherianSpace H := NoetherianSpace.set (H : Set G)
  obtain ⟨K, hcK, hiK, hfK⟩ := exists_irreducible_finite_index (G := H)
    (fun x ↦ ((hc x.val).comp continuous_subtype_val).subtype_mk _)
    (fun y ↦ ((hc' y.val).comp continuous_subtype_val).subtype_mk _)
  refine ⟨K.map H.subtype, ?_, hH.isClosedEmbedding_subtypeVal.isClosedMap _ hcK,
    hiK.image _ continuous_subtype_val.continuousOn, ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    exact x.property
  · rwa [AddSubgroup.relIndex, AddSubgroup.addSubgroupOf,
      AddSubgroup.comap_map_eq_self_of_injective H.subtype_injective]

end SAV
