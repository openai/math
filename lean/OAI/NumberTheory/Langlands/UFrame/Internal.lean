module

public import OAI.NumberTheory.Langlands.UFrame.Germ
import OAI.NumberTheory.Langlands.UFrame.Saturation

/-!
# Internal sets and saturation
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.UFrame

open Filter Set

variable {I : Type*} (U : UFrame I) {X : I → Type*}

/-- Set in the ultraproduct given by a family of sets. -/
def internalSet (s : ∀ i, Set (X i)) : Set (U.Germ X) :=
  {x | U.Pred (fun i y => y ∈ s i) x}

@[simp] theorem cls_mem_internalSet (x : ∀ i, X i) (s : ∀ i, Set (X i)) :
    U.cls x ∈ U.internalSet s ↔ ∀ᶠ i in U.f, x i ∈ s i := .rfl

theorem internalSet_empty :
    U.internalSet (fun i => (∅ : Set (X i))) = ∅ := by
  ext x; obtain ⟨_, rfl⟩ := U.cls_surjective x
  simp only [cls_mem_internalSet, mem_empty_iff_false, eventually_const]

theorem internalSet_univ :
    U.internalSet (fun i => (univ : Set (X i))) = univ := by
  ext x; obtain ⟨_, rfl⟩ := U.cls_surjective x; simp

variable (s t : ∀ i, Set (X i))

theorem internalSet_inter :
    U.internalSet (fun i => s i ∩ t i) = U.internalSet s ∩ U.internalSet t := by
  ext x; obtain ⟨_, rfl⟩ := U.cls_surjective x; simp [eventually_and]

theorem internalSet_union :
    U.internalSet (fun i => s i ∪ t i) = U.internalSet s ∪ U.internalSet t := by
  ext x; obtain ⟨_, rfl⟩ := U.cls_surjective x; simp [Ultrafilter.eventually_or]

theorem internalSet_compl : U.internalSet (fun i => (s i)ᶜ) = (U.internalSet s)ᶜ := by
  ext x; obtain ⟨_, rfl⟩ := U.cls_surjective x; exact Ultrafilter.eventually_not

section

variable [∀ i, Nonempty (X i)]

theorem internalSet_subset :
    U.internalSet s ⊆ U.internalSet t ↔ ∀ᶠ i in U.f, s i ⊆ t i := by
  change (∀ ⦃x⦄, _) ↔ (∀ᶠ i in U.f, ∀ ⦃x⦄, _)
  rw [U.cls_surjective.forall, U.eventually_forall]
  simp only [cls_mem_internalSet, Ultrafilter.eventually_imp]

theorem internalSet_eq :
    U.internalSet s = U.internalSet t ↔ ∀ᶠ i in U.f, s i = t i := by
  simp only [Subset.antisymm_iff, internalSet_subset, eventually_and]

theorem disjoint_internalSet :
    Disjoint (U.internalSet s) (U.internalSet t) ↔ ∀ᶠ i in U.f, Disjoint (s i) (t i) := by
  simp only [Set.disjoint_iff_inter_eq_empty, ← internalSet_inter]
  rw [← U.internalSet_empty, internalSet_eq]

end


/-- Sets given by internal predicates. -/
def IsInternal {U : UFrame I} (s : Set (U.Germ X)) : Prop :=
  s ∈ range U.internalSet

theorem isInternal_internalSet : IsInternal (U.internalSet s) := ⟨_,rfl⟩

namespace IsInternal

variable {U} {s t : Set (U.Germ X)}

theorem empty : IsInternal (∅ : Set (U.Germ X)) := ⟨_, U.internalSet_empty⟩

theorem univ : IsInternal (univ : Set (U.Germ X)) := ⟨_, U.internalSet_univ⟩

theorem union (hs : IsInternal s) (ht : IsInternal t) : IsInternal (s ∪ t) := by
  obtain ⟨s, rfl⟩ := hs
  obtain ⟨t, rfl⟩ := ht
  exact ⟨_, U.internalSet_union _ _⟩

theorem inter (hs : IsInternal s) (ht : IsInternal t) : IsInternal (s ∩ t) := by
  obtain ⟨s, rfl⟩ := hs
  obtain ⟨t, rfl⟩ := ht
  exact ⟨_, U.internalSet_inter _ _⟩

theorem compl (hs : IsInternal s) : IsInternal sᶜ := by
  obtain ⟨s, rfl⟩ := hs
  exact ⟨_, U.internalSet_compl _⟩

theorem sdiff (hs : IsInternal s) (ht : IsInternal t) : IsInternal (s \ t) :=
  hs.inter ht.compl


variable [U.CI] [∀ i, Nonempty (X i)] {K : Type*} [Countable K] {t : K → Set (U.Germ X)}

theorem nonempty_iInter (ht : ∀ k, IsInternal (t k))
    (h : ∀ d : Finset K, (⋂ k ∈ d, t k).Nonempty) : (⋂ k, t k).Nonempty := by
  choose a ha using ht
  obtain ⟨x,hx⟩ := U.saturation (P := fun i k x => x ∈ a k i) (by
    intro d
    obtain ⟨x,hx⟩ := h d
    obtain ⟨y,rfl⟩ := U.cls_surjective x
    refine U.eventually_exists.mpr ⟨y, (eventually_all_finite d.finite_toSet).mpr ?_⟩
    intro k hk
    exact (U.cls_mem_internalSet y _).mp (ha k ▸ mem_iInter₂.mp hx k hk))
  exact ⟨U.cls x, mem_iInter.mpr fun k => ha k ▸ hx k⟩

theorem finite_subcover (hs : IsInternal s) (ht : ∀ k, IsInternal (t k))
    (h : s ⊆ ⋃ k, t k) : ∃ d : Finset K, s ⊆ ⋃ k ∈ d, t k := by
  cases isEmpty_or_nonempty K
  · exact ⟨∅, h.trans (iUnion_subset fun k => isEmptyElim k)⟩
  by_contra! bad
  obtain ⟨x,hx⟩ := nonempty_iInter (fun k => hs.sdiff (ht k)) (by
    intro d
    obtain ⟨x,hx,hxt⟩ := Set.not_subset.mp (bad d)
    exact ⟨_,mem_iInter₂.mpr fun k hk => ⟨hx,mt (mem_biUnion hk) hxt⟩⟩)

  rw [mem_iInter] at hx
  obtain ⟨k,hk⟩ := mem_iUnion.mp (h (hx (Classical.ofNonempty)).1)
  exact (hx k).2 hk

end IsInternal

end OAI.NumberTheory.Langlands.UFrame
