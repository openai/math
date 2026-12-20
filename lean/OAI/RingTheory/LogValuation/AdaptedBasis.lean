module

public import OAI.RingTheory.LogValuation.GradedIndependence
public import OAI.RingTheory.Dimension.ExtendedRank

/-!
# Bases adapted to a valuation

In a finite-dimensional subspace over a trivially valued field, there are
at most as many distinct finite values as the dimension. For
a faithful valuation there is a basis whose principal symbols are linearly
independent. Thus forming the graded subspace preserves dimension.
-/

@[expose] public section

open Set Function

open OAI.RingTheory.Dimension

namespace OAI.RingTheory.LogValuation

variable {A Γ k ι : Type*} [CommRing A]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [Field k] [Algebra k A]
  (v : LogValuation A Γ) [v.Trivial k] (U : Submodule k A)

variable (k) in
lemma linearIndependent_principalSymbol_of_injective {x : ι → A}
    (hne : ∀ i, v (x i) ≠ ⊥)
    (hinj : Injective (v ∘ x)) :
    LinearIndependent k (v.principalSymbol ∘ x) := by
  apply v.grading.linearIndependent_of_injective k (fun i => v.hasDegree_principalSymbol _)
    (fun i => v.principalSymbol_eq_zero.not.mpr (hne i))
  intro i j hij
  apply hinj
  change v.value (x i) = v.value (x j) at hij
  change v (x i) = v (x j)
  rw [v.eq_value_of_ne_bot (hne i), hij, ← v.eq_value_of_ne_bot (hne j)]

lemma encard_image_sdiff_bot_le :
    (v '' (U : Set A) \ {⊥}).encard ≤ enatRank k U := by
  let s := v '' (U : Set A) \ {⊥}
  have h (g : s) : ∃ a : U, v a = g.val := by
    rcases g.property.1 with ⟨a, ha, he⟩
    exact ⟨⟨a, ha⟩, he⟩
  choose x hx using h
  suffices LinearIndependent k x from LinearIndependent.card_le_enatRank this
  apply LinearIndependent.of_comp U.subtype
  apply v.linearIndependent_of_principalSymbol
  apply v.linearIndependent_principalSymbol_of_injective k
  · exact fun g => (hx g).symm ▸ show g.val ≠ ⊥ from g.property.2
  · exact fun i j hij => Subtype.ext (((hx i).symm.trans hij).trans (hx j))

lemma encard_image_le :
    (v '' (U : Set A)).encard ≤ enatRank k U + 1 := by
  rw [← encard_sdiff_singleton_add_one (mem_image_of_mem v (U.zero_mem)), v.map_zero]
  exact add_le_add_left (v.encard_image_sdiff_bot_le U) _

lemma finite_image [Module.Finite k U] :
    (v '' (U : Set A)).Finite :=
  encard_lt_top_iff.mp <| (v.encard_image_le U).trans_lt
    (ENat.add_lt_top.mpr ⟨enatRank_lt_top k U, by simp⟩)

/-- Associated graded of a subspace, embedded in the ambient associated graded. -/
noncomputable def gradedSubmodule : Submodule k v.AssociatedGraded :=
  Submodule.span k (v.principalSymbol '' (U : Set A))

variable {U}

lemma principalSymbol_mem_gradedSubmodule {a : A} (ha : a ∈ U) : v.principalSymbol a ∈ v.gradedSubmodule U :=
  Submodule.subset_span (mem_image_of_mem v.principalSymbol ha)

lemma gradedSubmodule_mono : Monotone (v.gradedSubmodule (k := k)) :=
  fun _ _ h => Submodule.span_mono (image_mono h)

lemma exists_initialForm_eq_proj {x : v.AssociatedGraded} (hx : x ∈ v.gradedSubmodule U) (d : Γ) :
    ∃ a ∈ U, v a ≤ ↑d ∧ v.initialForm d a = v.grading.proj d x := by
  induction hx using Submodule.span_induction with
  | mem _ hx =>
    rcases hx with ⟨a, ha, rfl⟩
    rw [v.proj_principalSymbol]
    by_cases h : v a = ↑d
    · exact ⟨a, ha, h.le, rfl⟩
    · rw [v.initialForm_eq_zero.mpr h]
      exact ⟨0, U.zero_mem, by simp, by simp⟩
  | zero => exact ⟨0, U.zero_mem, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, had, he⟩ := hx
    obtain ⟨b, hb, hbd, hf⟩ := hy
    exact ⟨_, U.add_mem ha hb, v.map_add_le had hbd, by rw [v.initialForm_add had hbd, he, hf, map_add]⟩
  | smul c x _ hx =>
    obtain ⟨a, ha, had, he⟩ := hx
    refine ⟨_, U.smul_mem c ha, ?_, by rw [v.initialForm_smul, he, v.grading.proj_smul]⟩
    by_cases h : c = 0
    · simp [h]
    · rwa [v.map_smul h]

lemma exists_sub_lt_of_principalSymbol_mem {a : A}
    (ha : v.principalSymbol a ∈ v.gradedSubmodule U) (hne : v a ≠ ⊥) :
    ∃ b ∈ U, v (a - b) < v a := by
  obtain ⟨b, hb, hbd, he⟩ := v.exists_initialForm_eq_proj ha (v.value a)
  rw [v.proj_principalSymbol] at he
  have had := v.eq_value_of_ne_bot hne
  refine ⟨b, hb, ?_⟩
  rw [had]
  refine lt_of_le_of_ne (v.map_sub_le had.le hbd) ?_
  rw [← v.initialForm_eq_zero, v.initialForm_sub had.le hbd, he, sub_self]

lemma eq_of_gradedSubmodule_le {T : Submodule k A} [Module.Finite k T] [v.Faithful]
    (hUT : U ≤ T) (h : v.gradedSubmodule T ≤ v.gradedSubmodule U) :
    U = T := by
  refine le_antisymm hUT ?_
  by_contra hne
  have hfin : (v '' ((T : Set A) \ (U : Set A))).Finite :=
    (v.finite_image T).subset (image_mono sdiff_subset)
  obtain ⟨_, ⟨a, ⟨haT, haU⟩, rfl⟩, hmin⟩ :=
    hfin.exists_minimal ((sdiff_nonempty.mpr hne).image v)
  have hna : v a ≠ ⊥ := v.eq_bot_iff.not.mpr (fun he => haU (he.symm ▸ U.zero_mem))
  obtain ⟨b, hb, hlt⟩ := v.exists_sub_lt_of_principalSymbol_mem
    (h (v.principalSymbol_mem_gradedSubmodule haT)) hna
  apply hlt.not_ge
  apply hmin _ hlt.le
  refine mem_image_of_mem v ⟨T.sub_mem haT (hUT hb), ?_⟩
  exact fun hab => haU (sub_add_cancel a b ▸ U.add_mem hab hb)

variable (U)
lemma enatRank_gradedSubmodule_le : enatRank k (v.gradedSubmodule U) ≤ enatRank k U := by
  obtain ⟨s, hs, _, hspan, hli⟩ :=
    exists_linearIndepOn_extension (linearIndepOn_empty k v.principalSymbol) (empty_subset (U : Set A))
  refine (Submodule.enatRank_mono (Submodule.span_le.mpr hspan)).trans ?_
  rw [LinearIndepOn.enatRank_span hli]
  suffices LinearIndependent k (fun i : s => (⟨i.val, hs i.property⟩ : U)) from
    LinearIndependent.card_le_enatRank this
  exact .of_comp U.subtype (v.linearIndependent_of_principalSymbol hli.linearIndependent)

section

variable [v.Faithful] [Module.Finite k U]

lemma exists_adapted_extension {t : Set A} (ht : t ⊆ U)
    (hli : LinearIndepOn k v.principalSymbol t) :
    ∃ s : Set A, t ⊆ s ∧ Submodule.span k s = U ∧ LinearIndepOn k v.principalSymbol s := by
  obtain ⟨s, hs, hts, hspan, hl⟩ := exists_linearIndepOn_extension hli ht
  refine ⟨s, hts, v.eq_of_gradedSubmodule_le (Submodule.span_le.mpr hs) ?_, hl⟩
  exact (Submodule.span_le.mpr hspan).trans (Submodule.span_mono
    (image_mono Submodule.subset_span))

lemma exists_adapted_set :
    ∃ s : Set A, Submodule.span k s = U ∧ LinearIndepOn k v.principalSymbol s := by
  obtain ⟨s, _, h⟩ := v.exists_adapted_extension U (empty_subset _) (linearIndepOn_empty _ _)
  exact ⟨s, h⟩

lemma exists_adapted_basis :
    ∃ b : Module.Basis (Fin (Module.finrank k U)) k U,
      LinearIndependent k (fun i => v.principalSymbol (b i : A)) := by
  obtain ⟨s, h, hs⟩ := v.exists_adapted_set U
  replace h : Submodule.span k (range ((↑) : s → A)) = U := by rwa [Subtype.range_coe]
  subst U
  let b := Module.Basis.span (v.linearIndependent_of_principalSymbol hs.linearIndependent)
  have := ENat.card_lt_top.mp ((Module.Basis.card_eq_enatRank b).symm ▸
    enatRank_lt_top k (Submodule.span k (range ((↑) : s → A))))
  let := Fintype.ofFinite s
  let e := Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b).symm
  refine ⟨b.reindex e, ?_⟩
  simp only [Module.Basis.reindex_apply, b, Module.Basis.span_apply]
  exact hs.linearIndependent.comp e.symm e.symm.injective

lemma enatRank_gradedSubmodule_finite : enatRank k (v.gradedSubmodule U) = enatRank k U := by
  obtain ⟨s, rfl, hs⟩ := v.exists_adapted_set U
  apply le_antisymm (v.enatRank_gradedSubmodule_le _)
  exact (enatRank_span_le k s).trans (LinearIndepOn.enatRank_span hs ▸ Submodule.enatRank_mono
    (Submodule.span_mono (image_mono Submodule.subset_span)))

end

lemma enatRank_gradedSubmodule [v.Faithful] : enatRank k (v.gradedSubmodule U) = enatRank k U := by
  apply le_antisymm (v.enatRank_gradedSubmodule_le U)
  refine ENat.forall_natCast_le_iff_le.mp fun n hn => ?_
  obtain ⟨x, hx⟩ := natCast_le_enatRank_iff.mp hn
  let T := Submodule.span k (range (U.subtype ∘ x))
  have : Module.Finite k T := Module.Finite.iff_fg.mpr (Submodule.fg_span (finite_range _))
  have hs : T ≤ U := Submodule.span_le.mpr (range_subset_iff.mpr fun i => (x i).property)
  refine le_trans ?_ (Submodule.enatRank_mono (v.gradedSubmodule_mono hs))
  rw [v.enatRank_gradedSubmodule_finite]
  simp only [T, (LinearIndependent.enatRank_span (hx.map' U.subtype (Submodule.ker_subtype U)))]
  simp

end OAI.RingTheory.LogValuation
