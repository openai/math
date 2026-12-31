module

public import OAI.NumberTheory.Langlands.SmRep.JordanHolder

/-!
# Finite length and subquotients
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

variable {π σ τ ν : SmRep G}

namespace SES

variable {f : π.Hom σ} {g : σ.Hom τ} (h : SES f g)
include h

lemma finiteLength (hp : π.FiniteLength) (ht : τ.FiniteLength) : σ.FiniteLength :=
  (HasFactors.ses h hp.hasFactors ht.hasFactors).finiteLength

lemma finiteLength_iff : σ.FiniteLength ↔ π.FiniteLength ∧ τ.FiniteLength := by
  refine ⟨fun hs => ?_, fun ht => h.finiteLength ht.1 ht.2⟩
  obtain ⟨_,_,_,hl,hr⟩ := hs.hasFactors.restrict_extension h.extension
  exact ⟨hl.finiteLength,hr.finiteLength⟩

lemma finiteLength_left (hs : σ.FiniteLength) : π.FiniteLength :=
  (h.finiteLength_iff.mp hs).1

lemma finiteLength_right (hs : σ.FiniteLength) : τ.FiniteLength :=
  (h.finiteLength_iff.mp hs).2

lemma factors (hs : σ.FiniteLength) : σ.factors = π.factors + τ.factors :=
  (HasFactors.ses h (h.finiteLength_left hs).hasFactors (h.finiteLength_right hs).hasFactors).factors

lemma factors_le_left (hs : σ.FiniteLength) : π.factors ≤ σ.factors := by
  rw [h.factors hs]; exact le_self_add

lemma factors_le_right (hs : σ.FiniteLength) : τ.factors ≤ σ.factors := by
  rw [h.factors hs]; exact le_add_self

end SES

lemma FiniteLength.of_injective (h : σ.FiniteLength) {f : π.Hom σ} (hf : Function.Injective f) :
    π.FiniteLength :=
  (f.ses_of_injective hf).finiteLength_left h

lemma FiniteLength.of_surjective (h : π.FiniteLength) {f : π.Hom σ} (hf : Function.Surjective f) :
    σ.FiniteLength :=
  (f.ses_of_surjective hf).finiteLength_right h

lemma IsSubquotient.finiteLength (h : π.IsSubquotient σ) (hs : σ.FiniteLength) :
    π.FiniteLength := by
  obtain ⟨_,_,_,hi,hp⟩ := h
  exact (hs.of_injective hi).of_surjective hp

lemma IsSubquotient.factors_le (h : π.IsSubquotient σ) (hs : σ.FiniteLength) :
    π.factors ≤ σ.factors := by
  obtain ⟨_,i,p,hi,hp⟩ := h
  exact ((p.ses_of_surjective hp).factors_le_right (hs.of_injective hi)).trans
    ((i.ses_of_injective hi).factors_le_left hs)

lemma FiniteLength.of_isIso (h : π.FiniteLength) (e : π.IsIso σ) : σ.FiniteLength :=
  e.finiteLength_iff.mp h

lemma FiniteLength.factors_eq_zero (h : π.FiniteLength) :
    π.factors = 0 ↔ Subsingleton π :=
  h.hasFactors.subsingleton_iff.symm

lemma FiniteLength.card_factors_pos (h : π.FiniteLength) :
    0 < π.factors.card ↔ Nontrivial π := by
  rw [Nat.pos_iff_ne_zero, Ne, Multiset.card_eq_zero, h.factors_eq_zero,
    not_subsingleton_iff_nontrivial]

namespace SES

variable {f : π.Hom σ} {g : σ.Hom τ} (h : SES f g)
include h

lemma card_factors (hs : σ.FiniteLength) :
    σ.factors.card = π.factors.card + τ.factors.card := by
  rw [h.factors hs, Multiset.card_add]

lemma card_factors_lt_left (hs : σ.FiniteLength) (ht : Nontrivial τ) :
    π.factors.card < σ.factors.card := by
  rw [h.card_factors hs]
  exact Nat.lt_add_of_pos_right ((h.finiteLength_right hs).card_factors_pos.mpr ht)

lemma card_factors_lt_right (hs : σ.FiniteLength) (hp : Nontrivial π) :
    τ.factors.card < σ.factors.card := by
  rw [h.card_factors hs]
  exact Nat.lt_add_of_pos_left ((h.finiteLength_left hs).card_factors_pos.mpr hp)

lemma surjective_of_card_factors_le (hs : σ.FiniteLength)
    (he : σ.factors.card ≤ π.factors.card) : Function.Surjective f :=
  h.subsingleton_iff_surjective.mp
    (not_nontrivial_iff_subsingleton.mp fun ht => (h.card_factors_lt_left hs ht).not_ge he)

lemma injective_of_card_factors_le (hs : σ.FiniteLength)
    (he : σ.factors.card ≤ τ.factors.card) : Function.Injective g :=
  h.subsingleton_iff_injective.mp
    (not_nontrivial_iff_subsingleton.mp fun hp => (h.card_factors_lt_right hs hp).not_ge he)

end SES

lemma Hom.injective_iff_surjective_FL (f : π.Hom σ) (hp : π.FiniteLength) (hs : σ.FiniteLength)
    (he : π.factors.card = σ.factors.card) :
    Function.Injective f ↔ Function.Surjective f :=
  ⟨fun hf => (f.ses_of_injective hf).surjective_of_card_factors_le hs he.ge,
   fun hf => (f.ses_of_surjective hf).injective_of_card_factors_le hp he.le⟩

lemma IsSubquotient.isIso_of_card_factors_le (h : π.IsSubquotient σ) (hs : σ.FiniteLength)
    (he : σ.factors.card ≤ π.factors.card) : π.IsIso σ := by
  obtain ⟨T,i,p,hi,hp⟩ := h
  have ht := hs.of_injective hi
  have l := i.ses_of_injective hi
  have r := p.ses_of_surjective hp
  have hi' := l.surjective_of_card_factors_le hs
    (he.trans (Multiset.card_le_card (r.factors_le_right ht)))
  have hp' := r.injective_of_card_factors_le ht
    ((Multiset.card_le_card (l.factors_le_left hs)).trans he)
  exact (p.ofBijective ⟨hp',hp⟩).isIso.symm.trans (i.ofBijective ⟨hi,hi'⟩).isIso

lemma IsSubquotient.antisymm (h : π.IsSubquotient σ) (h' : σ.IsSubquotient π)
    (hs : σ.FiniteLength) : π.IsIso σ :=
  h.isIso_of_card_factors_le hs (Multiset.card_le_card (h'.factors_le (h.finiteLength hs)))

lemma finiteLength_of_mem_factors {x : Irr G} (h : x ∈ π.factors) : π.FiniteLength :=
  finiteLength_of_factors_ne_zero fun e => Multiset.notMem_zero x (e ▸ h)

lemma HasFactors.isSubquotient {m} (h : π.HasFactors m) {x : Irr G} (hx : x ∈ m) :
    x.out.IsSubquotient π := by
  induction h with
  | zero => exact (Multiset.notMem_zero _ hx).elim
  | one e =>
    rw [Multiset.mem_singleton.mp hx]
    exact e.symm.isSubquotient
  | ses he _ _ il ir =>
    rcases Multiset.mem_add.mp hx with hx | hx
    · exact (il hx).trans he.isSubquotient_left
    · exact (ir hx).trans he.isSubquotient_right

lemma isSubquotient_of_mem_factors {x : Irr G} (h : x ∈ π.factors) :
    x.out.IsSubquotient π :=
  (finiteLength_of_mem_factors h).hasFactors.isSubquotient h

lemma FiniteLength.mem_factors (h : π.FiniteLength) {x : Irr G} :
    x ∈ π.factors ↔ x.out.IsSubquotient π :=
  ⟨isSubquotient_of_mem_factors,
   fun h' => Multiset.mem_of_le (h'.factors_le h) (by simp)⟩

lemma FiniteLength.irr_mem_factors (h : π.FiniteLength) (hs : σ.Irred) :
    σ.irr hs ∈ π.factors ↔ σ.IsSubquotient π := by
  rw [h.mem_factors]
  exact (σ.isIso_out.isSubquotient_iff (.refl π)).symm

lemma factors_singleton_iff {x : Irr G} :
    π.factors = {x} ↔ π.IsIso x.out := by
  refine ⟨fun e => ?_, fun h => (HasFactors.one h).factors⟩
  have hm : x ∈ π.factors := by rw [e]; simp
  exact ((isSubquotient_of_mem_factors hm).isIso_of_card_factors_le
    (finiteLength_of_mem_factors hm) (by rw [e,x.factors_out])).symm

lemma irred_iff_card_factors : π.Irred ↔ π.factors.card = 1 := by
  rw [Multiset.card_eq_one]
  exact ⟨fun h => ⟨_, h.factors⟩,
    fun ⟨x,e⟩ => (factors_singleton_iff.mp e).irred_iff.mpr x.irred⟩

end OAI.NumberTheory.Langlands.SmRep
