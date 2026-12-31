module

public import OAI.NumberTheory.Langlands.SmRep.LengthBasic

/-!
# Finite length induction principles
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

variable {π σ τ ν : SmRep G}

lemma exists_ses_of_not_irred (hn : Nontrivial σ) (h : ¬ σ.Irred) :
    ∃ (π τ : SmRep G) (i : π.Hom σ) (p : σ.Hom τ), SES i p ∧ Nontrivial π ∧ Nontrivial τ := by
  rw [irred_iff, not_and_or, not_forall] at h
  obtain ⟨S,hS⟩ := h.resolve_left (not_not.mpr hn)
  obtain ⟨hl,hr⟩ := not_or.mp hS
  exact ⟨_,_,_,_,S.ses,S.nontrivial_sub_iff.mpr hl,S.nontrivial_quot_iff.mpr hr⟩

namespace FiniteLength

lemma of_measure (ν : SmRep G) (μ : SmRep G → ℕ)
    (hpos : ∀ π : SmRep G, π.IsSubquotient ν → Nontrivial π → 0 < μ π)
    (hadd : ∀ {π σ τ : SmRep G} {i : π.Hom σ} {p : σ.Hom τ},
      SES i p → σ.IsSubquotient ν → μ π + μ τ ≤ μ σ) : ν.FiniteLength := by
  suffices ∀ σ : SmRep G, σ.IsSubquotient ν → σ.FiniteLength from this _ (.refl ν)
  intro σ
  induction σ using (measure μ).wf.induction with
  | h σ ih =>
    intro hs
    rcases subsingleton_or_nontrivial σ with hz | hn
    · exact .of_subsingleton hz
    by_cases h : σ.Irred
    · exact h.finiteLength
    obtain ⟨π,τ,_,_,e,hp,ht⟩ := exists_ses_of_not_irred hn h
    have hl := e.isSubquotient_left.trans hs
    have hr := e.isSubquotient_right.trans hs
    have lp : μ π < μ σ := lt_of_lt_of_le (Nat.lt_add_of_pos_right (hpos τ hr ht)) (hadd e hs)
    have lt : μ τ < μ σ := lt_of_lt_of_le (Nat.lt_add_of_pos_left (hpos π hl hp)) (hadd e hs)
    exact e.finiteLength (ih π lp hl) (ih τ lt hr)

variable {P : SmRep G → Prop}

lemma strong_induction (h : ν.FiniteLength)
    (step : ∀ σ : SmRep G, σ.IsSubquotient ν →
      (∀ τ : SmRep G, τ.IsSubquotient σ → (¬ τ.IsIso σ) → P τ) → P σ) :
    P ν := by
  suffices ∀ σ : SmRep G, σ.IsSubquotient ν → P σ from this _ (.refl ν)
  intro σ
  induction σ using (measure (fun σ : SmRep G => σ.factors.card)).wf.induction with
  | h σ ih =>
    intro hs
    apply step σ hs
    intro τ ht ne
    exact ih τ (lt_of_not_ge (fun he => ne (ht.isIso_of_card_factors_le (hs.finiteLength h) he)))
      (ht.trans hs)

lemma induction_subquotient (h : ν.FiniteLength)
    (zero : ∀ π : SmRep G, Subsingleton π → π.IsSubquotient ν → P π)
    (irred : ∀ π : SmRep G, π.Irred → π.IsSubquotient ν → P π)
    (ses : ∀ {π σ τ : SmRep G} {i : π.Hom σ} {p : σ.Hom τ},
      SES i p → σ.IsSubquotient ν → Nontrivial π → Nontrivial τ → P π → P τ → P σ) :
    P ν := by
  apply h.strong_induction
  intro σ hs ih
  rcases subsingleton_or_nontrivial σ with hz | hn
  · exact zero σ hz hs
  by_cases hir : σ.Irred
  · exact irred σ hir hs
  obtain ⟨π,τ,_,_,e,hp,ht⟩ := exists_ses_of_not_irred hn hir
  have hfl := hs.finiteLength h
  apply ses e hs hp ht
  · exact ih π e.isSubquotient_left fun hi => (e.card_factors_lt_left hfl ht).ne
      (congrArg Multiset.card hi.factors_eq)
  · exact ih τ e.isSubquotient_right fun hi => (e.card_factors_lt_right hfl hp).ne
      (congrArg Multiset.card hi.factors_eq)

lemma induction (h : ν.FiniteLength)
    (zero : ∀ π : SmRep G, Subsingleton π → P π)
    (irred : ∀ π : SmRep G, π.Irred → P π)
    (ses : ∀ {π σ τ : SmRep G} {i : π.Hom σ} {p : σ.Hom τ},
      SES i p → σ.FiniteLength → P π → P τ → P σ) :
    P ν :=
  h.induction_subquotient (fun π hz _ => zero π hz) (fun π hi _ => irred π hi)
    (fun e hs _ _ => ses e (hs.finiteLength h))

lemma exists_irred_sub (h : π.FiniteLength) (hn : Nontrivial π) :
    ∃ (σ : SmRep G) (i : σ.Hom π), σ.Irred ∧ Function.Injective i := by
  revert hn
  refine h.induction_subquotient (P := fun π => Nontrivial π →
    ∃ (σ : SmRep G) (i : σ.Hom π), σ.Irred ∧ Function.Injective i) ?_ ?_ ?_
  · exact fun π hz _ hn => (not_subsingleton π hz).elim
  · exact fun π hp _ _ => ⟨π,.id π,hp,fun _ _ h => h⟩
  · intro π σ τ i p e _ hp _ ih _ _
    obtain ⟨_,j,hj,hj'⟩ := ih hp
    exact ⟨_,i.comp j,hj,e.injective.comp hj'⟩

lemma exists_irred_quot (h : π.FiniteLength) (hn : Nontrivial π) :
    ∃ (σ : SmRep G) (p : π.Hom σ), σ.Irred ∧ Function.Surjective p := by
  revert hn
  refine h.induction_subquotient (P := fun π => Nontrivial π →
    ∃ (σ : SmRep G) (p : π.Hom σ), σ.Irred ∧ Function.Surjective p) ?_ ?_ ?_
  · exact fun π hz _ hn => (not_subsingleton π hz).elim
  · exact fun π hp _ _ => ⟨π,.id π,hp,fun x => ⟨x,rfl⟩⟩
  · intro π σ τ i p e _ _ ht _ ih _
    obtain ⟨_,q,hq,hq'⟩ := ih ht
    exact ⟨_,q.comp p,hq,hq'.comp e.surjective⟩

lemma induction_sub (h : ν.FiniteLength)
    (zero : ∀ π : SmRep G, Subsingleton π → π.IsSubquotient ν → P π)
    (step : ∀ {π σ τ : SmRep G} {i : π.Hom σ} {p : σ.Hom τ},
      SES i p → σ.IsSubquotient ν → π.Irred → P τ → P σ) :
    P ν := by
  apply h.strong_induction
  intro σ hs ih
  rcases subsingleton_or_nontrivial σ with hz | hn
  · exact zero σ hz hs
  have hfl := hs.finiteLength h
  obtain ⟨π,i,hp,hi⟩ := hfl.exists_irred_sub hn
  have e := i.ses_of_injective hi
  exact step e hs hp (ih _ e.isSubquotient_right fun hi =>
    (e.card_factors_lt_right hfl hp.nontrivial).ne (congrArg Multiset.card hi.factors_eq))

lemma induction_quot (h : ν.FiniteLength)
    (zero : ∀ π : SmRep G, Subsingleton π → π.IsSubquotient ν → P π)
    (step : ∀ {π σ τ : SmRep G} {i : π.Hom σ} {p : σ.Hom τ},
      SES i p → σ.IsSubquotient ν → τ.Irred → P π → P σ) :
    P ν := by
  apply h.strong_induction
  intro σ hs ih
  rcases subsingleton_or_nontrivial σ with hz | hn
  · exact zero σ hz hs
  have hfl := hs.finiteLength h
  obtain ⟨τ,p,ht,hp⟩ := hfl.exists_irred_quot hn
  have e := p.ses_of_surjective hp
  exact step e hs ht (ih _ e.isSubquotient_left fun hi =>
    (e.card_factors_lt_left hfl ht.nontrivial).ne (congrArg Multiset.card hi.factors_eq))

lemma induction_factors (h : ν.FiniteLength)
    (zero : ∀ π : SmRep G, Subsingleton π → P π)
    (iso : ∀ {π σ : SmRep G}, π.IsIso σ → P π → P σ)
    (ses : ∀ {π σ τ : SmRep G} {i : π.Hom σ} {p : σ.Hom τ},
      SES i p → σ.IsSubquotient ν → P π → P τ → P σ)
    (support : ∀ x ∈ ν.factors, P x.out) :
    P ν :=
  h.induction_subquotient (fun π hz _ => zero π hz)
    (fun π hp hπ => iso π.isIso_out.symm (support _ ((h.irr_mem_factors hp).mpr hπ)))
    (fun e hs _ _ => ses e hs)

lemma eq_sum_factors (h : ν.FiniteLength)
    {A : Type*} [AddCommMonoid A] (F : SmRep G → A)
    (zero : ∀ π : SmRep G, Subsingleton π → F π = 0)
    (iso : ∀ {π σ : SmRep G}, π.IsIso σ → F π = F σ)
    (ses : ∀ {π σ τ : SmRep G} {i : π.Hom σ} {p : σ.Hom τ},
      SES i p → σ.IsSubquotient ν → F σ = F π + F τ) :
    F ν = (ν.factors.map fun x => F x.out).sum := by
  refine h.induction_subquotient (P := fun π => F π = (π.factors.map fun x => F x.out).sum)
    ?_ ?_ ?_
  · intro π hz _
    simp [factors_of_subsingleton hz, zero π hz]
  · intro π hp _
    rw [hp.factors, Multiset.map_singleton, Multiset.sum_singleton]
    exact iso π.isIso_out
  · intro π σ τ _ _ e hs _ _ hl hr
    rw [ses e hs, e.factors (hs.finiteLength h), Multiset.map_add, Multiset.sum_add, hl, hr]

end FiniteLength

end OAI.NumberTheory.Langlands.SmRep
