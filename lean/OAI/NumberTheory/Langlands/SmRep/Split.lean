module

public import OAI.NumberTheory.Langlands.SmRep.Semisimple

/-!
# Splitting criterion for semisimplicity
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

variable {π σ τ : SmRep G}

lemma SES.splits_iff {i : π.Hom σ} {p : σ.Hom τ} (h : SES i p) :
    (∃ r : σ.Hom π, Function.LeftInverse r i) ↔
     ∃ j : τ.Hom σ, Function.RightInverse j p := by
  constructor
  · rintro ⟨r,hr⟩
    refine ⟨h.desc (Hom.id σ - i.comp r) (by intro; simp [hr _]),fun x => ?_⟩
    obtain ⟨y,rfl⟩ := h.surjective x
    simp [h.comp_apply]
  · rintro ⟨j,hj⟩
    refine ⟨h.lift (Hom.id σ - j.comp p) (by intro; simp [hj _]),fun x => h.injective ?_⟩
    simp [h.comp_apply]

lemma Semisimple.of_retract
    (h : ∀ {σ : SmRep G} {i : σ.Hom π}, Function.Injective i →
      ∃ r : π.Hom σ, Function.LeftInverse r i) : π.Semisimple := by
  intro S hs
  by_contra hn
  obtain ⟨j,hj⟩ := S.ses.splits_iff.mp (h S.ses.injective)
  obtain ⟨σ,hσ,ν,i,p,hi,hp⟩ := exists_irred_isSubquotient _ (S.nontrivial_quot_iff.mpr hn)
  let f := j.comp i
  have hf : Function.Injective f := (Function.LeftInverse.injective hj).comp hi
  have ex := p.ses_of_surjective hp
  obtain ⟨r,hr⟩ := h (i := f.comp p.ker.incl) (hf.comp ex.injective)
  obtain ⟨k,hk⟩ := ex.splits_iff.mp ⟨r.comp f,hr⟩
  apply Hom.ne_zero_of_injective (f := i.comp k)
    (hi.comp (Function.LeftInverse.injective hk)) hσ.nontrivial
  refine Hom.ext fun x => ?_
  rw [← hj (i.comp k x)]
  exact (S.proj_eq_zero _).mpr (hs σ hσ (f.comp k) ⟨x,rfl⟩)

end OAI.NumberTheory.Langlands.SmRep
