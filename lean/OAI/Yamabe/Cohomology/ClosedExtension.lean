module

public import OAI.Yamabe.Cohomology.CompactSupports
public import OAI.Yamabe.Cohomology.CohomologyAlgebra
import OAI.Yamabe.Cohomology.ApproximateRetraction
public import Mathlib.Topology.GDelta.MetrizableSpace
public import Mathlib.Topology.Sets.Opens
import OAI.Yamabe.Cohomology.Prism

namespace OAI

/-!
# Extension near closed subsets

For a closed embedding `i : X → Y` with metrizable target.

* `A.extend`: extend an arbitrary cochain, with control on supports both of the
  extension itself and of its coboundary.
* `A.extend_d`: extend a cochain such that near X, the extension has a prescribed
  (compatible) coboundary.
* `H.taut_{inj, surj}`: cohomology of X is the colimit over neighbourhoods.

Proof: choose a possibly discontinuous retraction (assuming X nonempty) that tends to
each point of X along its neighbourhood filter in Y. On raw Alexander–Spanier cochains take
pullback and prism homotopy against the identity. This works modulo locally-zero
near X. Finally cut off near the desired support.
-/

open Set Filter Topology TopologicalSpace

namespace Yamabe.Cohomology.AlexanderSpanier

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

open TupleCochain in
private theorem TupleCochain.prism_zero_near {y : Y} {f : Y → Y}
    (hf : Tendsto f (𝓝 y) (𝓝 y))
    {b : TupleCochain Y} (hb : GermEq y b 0) :
    GermEq y (prism f id b) 0 := by
  obtain ⟨U, hu, h⟩ := hb
  refine ⟨_, inter_mem hu (hf hu), ?_⟩
  rw [Agrees, map_zero, ← vanish_iff]
  exact vanish_prism (t := U) (fun _ h => h.2) (fun _ h => h.1) (by
    rw [vanish_iff, h, map_zero])

variable [MetrizableSpace Y]
variable {i : C(X, Y)} {a : cochainComplex X} {b : cochainComplex Y} {U : Set Y}

namespace cochainComplex

private theorem extend_aux (hi : IsClosedEmbedding i)
    (ha : (cochainComplex X).d a = pull i b) (hb : ∀ x, i x ∉ supp ((cochainComplex Y).d b)) :
    ∃ c : cochainComplex Y, pull i c = a ∧
      (∀ x, GermEq (i x) ((cochainComplex Y).d c) b) ∧
      i ⁻¹' supp c ⊆ supp a ∪ i ⁻¹' supp b := by
  rcases isEmpty_or_nonempty X with h | h
  · exact ⟨0, GermEq.ext (fun x => isEmptyElim x), fun x => isEmptyElim x,
      fun {x} => isEmptyElim x⟩
  obtain ⟨g, hg, hg'⟩ := exists_continuousAt_leftInverse hi
  have tg (x : X) : Tendsto g (𝓝 (i x)) (𝓝 x) := by
    simpa only [hg x] using (hg' x).tendsto
  have t (x : X) : Tendsto (i ∘ g) (𝓝 (i x)) (𝓝 (i x)) :=
    (i.continuous.tendsto x).comp (tg x)
  obtain ⟨a, rfl⟩ := of_surjective a
  obtain ⟨b, rfl⟩ := of_surjective b
  refine ⟨of (TupleCochain.pull g a + TupleCochain.prism (i ∘ g) id b), ?_, ?_, ?_⟩
  · rw [pull_of, map_add, ← TupleCochain.pull_comp, TupleCochain.pull_prism, Function.comp_assoc,
        show g ∘ i = id from funext hg, Function.comp_id, Function.id_comp,
        TupleCochain.prism_self, LinearMap.zero_apply, add_zero, TupleCochain.pull_id]
  · intro x
    have hp := notMem_supp.mp (hb x)
    rw [d_of, GermEq.of_zero_iff] at hp
    rw [d_of, pull_of] at ha
    rw [d_of, GermEq.of_iff, map_add, ← TupleCochain.pull_d,
        eq_sub_of_add_eq (TupleCochain.d_prism (i ∘ g) id b), TupleCochain.pull_id]
    have hgerm := ((of_eq.mp ha x).pull (tg x)).add
      ((TupleCochain.GermEq.rfl (a := b - TupleCochain.pull (i ∘ g) b)).sub
        (TupleCochain.prism_zero_near (t x) hp))
    simpa only [← TupleCochain.pull_comp, sub_zero, add_sub_cancel] using hgerm
  · apply compl_subset_compl.mp
    intro x hx
    have hx' : x ∉ supp (of a) := fun hn => hx (.inl hn)
    have hx'' : i x ∉ supp (of b) := fun hn => hx (.inr hn)
    rw [notMem_supp, GermEq.of_zero_iff] at hx' hx''
    apply notMem_supp.mpr
    rw [GermEq.of_zero_iff]
    simpa only [map_zero, zero_add] using
      (hx'.pull (tg x)).add (TupleCochain.prism_zero_near (t x) hx'')

/-- Extend a cochain such that near X, it has prescribed (compatible)
coboundary. With support control. -/
public theorem extend_d (hi : IsClosedEmbedding i)
    (ha : (cochainComplex X).d a = pull i b) (hb : ∀ x, i x ∉ supp ((cochainComplex Y).d b))
    (hu : IsOpen U) (hs : supp a ∪ i ⁻¹' supp b ⊆ i ⁻¹' U) :
    ∃ c : cochainComplex Y, pull i c = a ∧
      (∀ x, GermEq (i x) ((cochainComplex Y).d c) b) ∧
      i ⁻¹' supp c ⊆ supp a ∪ i ⁻¹' supp b ∧ supp c ⊆ U := by
  obtain ⟨c, hc, hnear, hsupp⟩ := extend_aux hi ha hb
  have hsub : range i ∩ supp c ⊆ U := by
    rintro _ ⟨⟨x, rfl⟩, hx⟩
    exact hs (hsupp hx)
  obtain ⟨V, hV, hV', hcl⟩ := normal_exists_closure_subset
    (hi.isClosed_range.inter (isClosed_supp c)) hu hsub
  have agree (x : X) : GermEq (i x) (indicator V * c) c := by
    by_cases hx : i x ∈ supp c
    · have h := near_indicator (hV.mem_nhds (hV' ⟨mem_range_self x, hx⟩))
      simpa using h.mul (GermEq.refl (a := c))
    · have h : i x ∉ supp (indicator V * c) := fun hn => hx (supp_mul_right _ _ hn)
      exact (notMem_supp.mp h).trans (notMem_supp.mp hx).symm
  refine ⟨indicator V * c, ?_, fun x => (agree x).d.trans (hnear x), ?_, ?_⟩
  · rw [← hc]
    exact GermEq.ext fun x => (agree x).pull
  · exact (preimage_mono (supp_mul_right ..)).trans hsupp
  · apply (supp_mul_left ..).trans
    rw [supp_indicator]
    exact hcl

/-- Extend a cochain, controlling support of both the extension and its
coboundary. In particular a cocycle extends to a cochain closed near X. -/
public theorem extend (hi : IsClosedEmbedding i)
    (a : cochainComplex X) (hu : IsOpen U) (hs : supp a ⊆ i ⁻¹' U) :
    ∃ c : cochainComplex Y, pull i c = a ∧
      i ⁻¹' supp c ⊆ supp a ∧
      i ⁻¹' supp ((cochainComplex Y).d c) ⊆ supp ((cochainComplex X).d a) ∧ supp c ⊆ U := by
  -- First extend the coboundary
  obtain ⟨b, hb, hnear, hsupp⟩ := extend_aux (a := (cochainComplex X).d a) (b := 0) hi
    (by rw [(cochainComplex X).d_comp_d, map_zero]) (by simp)
  simp only [supp_zero, preimage_empty, union_empty] at hsupp
  have h : supp a ∪ i ⁻¹' supp b ⊆ supp a :=
    union_subset Subset.rfl (hsupp.trans (supp_d _))
  obtain ⟨c, hc, hc', hcs, hcu⟩ :=
    extend_d hi hb.symm (fun x => notMem_supp.mpr (hnear x)) hu (h.trans hs)
  refine ⟨c, hc, hcs.trans h, ?_, hcu⟩
  refine Subset.trans ?_ hsupp
  apply compl_subset_compl.mp
  exact fun x hx => notMem_supp.mpr ((hc' x).trans (notMem_supp.mp hx))

end cochainComplex

public section

theorem RationalComplex.HasDegree.extend {n : ℤ} (ha : (cochainComplex X).HasDegree n a)
    (hi : IsClosedEmbedding i) (hu : IsOpen U) (hs : supp a ⊆ i ⁻¹' U) :
    ∃ c : cochainComplex Y, cochainComplex.pull i c = a ∧
      i ⁻¹' supp c ⊆ supp a ∧
      i ⁻¹' supp ((cochainComplex Y).d c) ⊆ supp ((cochainComplex X).d a) ∧ supp c ⊆ U ∧ (cochainComplex Y).HasDegree n c := by
  obtain ⟨c, hc, hcs, hcd, hcu⟩ := cochainComplex.extend hi a hu hs
  refine ⟨(cochainComplex Y).p n c, ?_, (preimage_mono (supp_p ..)).trans hcs, ?_,
      (supp_p ..).trans hcu, (cochainComplex Y).hasDegree_p ..⟩
  · rw [← cochainComplex.p_pull, hc, ha.eq]
  · rw [(cochainComplex Y).d_project]
    exact (preimage_mono (supp_p ..)).trans hcd

namespace H

/-- If a cohomology class pulls back to zero, then it is zero in
some neighbourhood of the closed subspace. -/
theorem taut_injective (hi : IsClosedEmbedding i) {α : H Y} (h : pull i α = 0) :
    ∃ U : Opens Y, (∀ x, i x ∈ U) ∧
      pull (⟨Subtype.val, continuous_subtype_val⟩ : C(U, Y)) α = 0 := by
  obtain ⟨b, hb, rfl⟩ := (cochainComplex Y).cl_surjective α
  rw [pull_cl i hb, (cochainComplex X).cl_zero (by rw [cochainComplex.d_pull, hb, map_zero])] at h
  obtain ⟨a, ha⟩ := h
  obtain ⟨c, _, hnear, _⟩ := cochainComplex.extend_aux hi ha (by simp [hb])
  let U : Opens Y := ⟨(supp ((cochainComplex Y).d c - b))ᶜ, (isClosed_supp _).isOpen_compl⟩
  refine ⟨U, fun x => notMem_supp.mpr (GermEq.sub_zero.mpr (hnear x)), ?_⟩
  let j : C(U, Y) := ⟨Subtype.val, continuous_subtype_val⟩
  have hp : (cochainComplex U).d (cochainComplex.pull j c) = cochainComplex.pull j b := by
    rw [cochainComplex.d_pull]
    exact GermEq.ext fun y => (GermEq.sub_zero.mp (notMem_supp.mp y.property)).pull
  rw [pull_cl j hb, ← hp, (cochainComplex U).cl_d]

/-- Every cohomology class extends to a neighbourhood. -/
theorem taut_surjective (hi : IsClosedEmbedding i) (α : H X) :
    ∃ (U : Opens Y) (h : ∀ x, i x ∈ U) (β : H U),
      pull (⟨_, i.continuous.subtype_mk h⟩ : C(X, U)) β = α := by
  obtain ⟨a, ha, rfl⟩ := (cochainComplex X).cl_surjective α
  obtain ⟨c, hc, hnear, _⟩ := cochainComplex.extend_aux (a := a) (b := 0) hi (by simp [ha]) (by simp)
  let U : Opens Y := ⟨(supp ((cochainComplex Y).d c))ᶜ, (isClosed_supp _).isOpen_compl⟩
  let j : C(U, Y) := ⟨Subtype.val, continuous_subtype_val⟩
  have hp : (cochainComplex U).d (cochainComplex.pull j c) = 0 := by
    rw [cochainComplex.d_pull, ← map_zero (cochainComplex.pull j)]
    exact GermEq.ext fun y => (notMem_supp.mp y.property).pull
  refine ⟨U, fun x => notMem_supp.mpr (hnear x), (cochainComplex U).cl (cochainComplex.pull j c), ?_⟩
  rw [pull_cl _ hp, ← cochainComplex.pull_comp]
  exact congrArg (cochainComplex X).cl hc

end H

end

end Yamabe.Cohomology.AlexanderSpanier

end OAI
