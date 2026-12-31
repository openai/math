module

public import OAI.NumberTheory.Langlands.SmRep.Subquotient
public import OAI.NumberTheory.Langlands.SmRep.Irred
public import OAI.NumberTheory.Langlands.SmRep.Refine

/-!
# Uniqueness of Jordan-Hölder factors
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

variable {π σ τ ν : SmRep G} {m n : Multiset (Irr G)}

lemma Irred.not_subsingleton (h : π.Irred) : ¬ Subsingleton π :=
  not_subsingleton_iff_nontrivial.mpr h.nontrivial

lemma SES.of_irred {i : π.Hom σ} {p : σ.Hom τ} (h : SES i p) (hs : σ.Irred) :
    (π.IsIso σ ∧ Subsingleton τ) ∨ (Subsingleton π ∧ σ.IsIso τ) := by
  rcases subsingleton_or_nontrivial π with hl | hl
  · exact .inr ⟨hl, h.isIso_right hl⟩
  · have hr := h.subsingleton_iff_surjective.mpr
      (hs.surjective (Hom.ne_zero_of_injective h.injective hl))
    exact .inl ⟨h.isIso_left hr, hr⟩

lemma Irred.hasFactors (h : π.Irred) : π.HasFactors {π.irr h} :=
  .one π.isIso_out

lemma IsExtension.hasFactors (h : σ.IsExtension π τ) (hp : π.HasFactors m)
    (ht : τ.HasFactors n) : σ.HasFactors (m + n) := by
  obtain ⟨_,_,h⟩ := h
  exact .ses h hp ht

namespace HasFactors

lemma of_isIso (h : π.HasFactors m) (e : π.IsIso σ) : σ.HasFactors m := by
  cases h with
  | zero h => exact .zero (e.subsingleton_iff.mp h)
  | one h => exact .one (e.symm.trans h)
  | ses he hl hr => exact .ses (he.iso_middle e.some) hl hr

lemma subsingleton_iff (h : π.HasFactors m) : Subsingleton π ↔ m = 0 := by
  induction h with
  | zero h => exact iff_of_true h rfl
  | @one π x e =>
      exact iff_of_false (e.irred_iff.mpr x.irred).not_subsingleton (by simp)
  | ses he _ _ hl hr => rw [he.subsingleton_iff, hl, hr]; simp

lemma singleton (h : π.HasFactors m) {x : Irr G} (e : π.IsIso x.out) : m = {x} := by
  induction h with
  | zero h => exact ((e.irred_iff.mpr x.irred).not_subsingleton h).elim
  | one h => rw [(Irr.out_isIso_iff _ _).mp (h.symm.trans e)]
  | ses he hl hr il ir =>
    rcases he.of_irred (e.irred_iff.mpr x.irred) with ⟨el,z⟩ | ⟨z,er⟩
    · rw [hr.subsingleton_iff.mp z, add_zero, il (el.trans e)]
    · rw [hl.subsingleton_iff.mp z, zero_add, ir (er.symm.trans e)]

/-- Restrict a composition series along any short exact sequence. -/
lemma restrict_extension (h : σ.HasFactors m) (e : σ.IsExtension π τ) :
    ∃ a b, m = a + b ∧ π.HasFactors a ∧ τ.HasFactors b := by
  induction h generalizing π τ with
  | zero hz =>
    obtain ⟨_,_,he⟩ := e
    obtain ⟨hl,hr⟩ := he.subsingleton_iff.mp hz
    exact ⟨0,0,(zero_add _).symm,.zero hl,.zero hr⟩
  | @one σ x h =>
    obtain ⟨_,_,he⟩ := e
    rcases he.of_irred (h.irred_iff.mpr x.irred) with ⟨el,z⟩ | ⟨z,er⟩
    · exact ⟨_,_,(add_zero _).symm,.one (el.trans h),.zero z⟩
    · exact ⟨_,_,(zero_add _).symm,.zero z,.one (er.symm.trans h)⟩
  | ses he _ _ il ir =>
    obtain ⟨_,_,_,_,e₁,e₂,e₃,e₄⟩ := he.extension.refine e
    obtain ⟨a,b,eq₁,ha,hb⟩ := il e₁
    obtain ⟨c,d,eq₂,hc,hd⟩ := ir e₂
    exact ⟨a+c,b+d,by rw [eq₁,eq₂,add_add_add_comm],e₃.hasFactors ha hc,e₄.hasFactors hb hd⟩

lemma unique (h : π.HasFactors m) (h' : π.HasFactors n) : m = n := by
  induction h generalizing n with
  | zero h => exact (h'.subsingleton_iff.mp h).symm
  | one e => exact (h'.singleton e).symm
  | ses he _ _ il ir =>
    obtain ⟨_,_,eq,ha,hb⟩ := h'.restrict_extension he.extension
    rw [eq, il ha, ir hb]

lemma finiteLength (h : π.HasFactors m) : π.FiniteLength := ⟨_,h⟩

end HasFactors

lemma FiniteLength.hasFactors (h : π.FiniteLength) : π.HasFactors π.factors := by
  rw [factors, dite_eq_left h]; exact h.choose_spec

lemma HasFactors.factors (h : π.HasFactors m) : π.factors = m :=
  h.finiteLength.hasFactors.unique h

lemma IsIso.hasFactors_iff (e : π.IsIso σ) : π.HasFactors m ↔ σ.HasFactors m :=
  ⟨fun h => h.of_isIso e, fun h => h.of_isIso e.symm⟩

lemma IsIso.finiteLength_iff (e : π.IsIso σ) : π.FiniteLength ↔ σ.FiniteLength :=
  exists_congr fun _ => e.hasFactors_iff

lemma IsIso.factors_eq (e : π.IsIso σ) : π.factors = σ.factors := by
  by_cases h : π.FiniteLength
  · exact (h.hasFactors.of_isIso e).factors.symm
  · have h' := e.finiteLength_iff.not.mp h
    rw [factors, dite_eq_right h, factors, dite_eq_right h']

lemma Irred.factors (h : π.Irred) : π.factors = {π.irr h} := h.hasFactors.factors

lemma Irred.finiteLength (h : π.Irred) : π.FiniteLength := h.hasFactors.finiteLength

lemma FiniteLength.of_subsingleton (h : Subsingleton π) : π.FiniteLength :=
  (HasFactors.zero h).finiteLength

lemma factors_of_subsingleton (h : Subsingleton π) : π.factors = 0 :=
  (HasFactors.zero h).factors

@[simp] lemma Irr.factors_out (x : Irr G) : x.out.factors = {x} :=
  (HasFactors.one (.refl x.out)).factors

lemma finiteLength_of_factors_ne_zero (h : π.factors ≠ 0) : π.FiniteLength :=
  by_contradiction fun h' => h (dite_eq_right h')

end OAI.NumberTheory.Langlands.SmRep
