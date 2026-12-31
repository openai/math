module

public import OAI.NumberTheory.Langlands.SmRep.Span
public import OAI.NumberTheory.Langlands.SmRep.Subquotient
public import OAI.NumberTheory.Langlands.SmRep.Irred

/-!
# Finite generation and irreducible quotients
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

variable {π σ τ ν : SmRep G}

def FG (π : SmRep G) : Prop := ∃ s : Set π, s.Finite ∧ π.span s = ⊤

namespace FG

lemma of_span_singleton {x : π} (h : π.span {x} = ⊤) : π.FG :=
  ⟨_,Set.finite_singleton x,h⟩

lemma of_subsingleton (h : Subsingleton π) : π.FG :=
  of_span_singleton (x := 0) (Sub.eq_top_iff _ |>.mpr fun x => by rw [h.elim x 0]; exact Sub.zero_mem _)

lemma of_surjective (h : π.FG) {f : π.Hom σ} (hf : Function.Surjective f) : σ.FG := by
  obtain ⟨s,hs,hg⟩ := h
  exact ⟨_,hs.image f,by rw [← map_span, hg, Sub.map_top, f.range_eq_top.mpr hf]⟩

lemma span {s : Set π} (h : s.Finite) : (π.sub (π.span s)).FG := by
  let S := π.span s
  refine ⟨S.incl ⁻¹' s, h.preimage S.ses.injective.injOn, ?_⟩
  apply Sub.map_injective S.ses.injective
  have hs : s ⊆ Set.range S.incl := fun _ hx => (S.mem_iff _).mp (π.subset_span hx)
  dsimp only
  rw [map_span, Set.image_preimage_eq_of_subset hs, Sub.map_top, S.range_incl]

lemma exists_eq_top (h : π.FG) {c : Set π.Sub} (hn : c.Nonempty)
    (hd : DirectedOn (· ≤ ·) c) (hc : sSup c = ⊤) : ⊤ ∈ c := by
  have aux (s : Set π) (hs : s.Finite) : ∃ S ∈ c, π.span s ≤ S := by
    induction s, hs using Set.Finite.induction_on with
    | empty =>
      obtain ⟨S,hS⟩ := hn
      exact ⟨S,hS,by simp⟩
    | @insert x s _ _ ih =>
      obtain ⟨S,hS,hs⟩ := ih
      obtain ⟨T,hT,hx⟩ := (Sub.mem_sSup_of_directed hn hd x).mp (by rw [hc]; trivial)
      obtain ⟨U,hU,hSU,hTU⟩ := hd S hS T hT
      refine ⟨U,hU,span_le.mpr ?_⟩
      rintro _ (rfl | hy)
      · exact hTU hx
      · exact hSU (hs (π.subset_span hy))
  obtain ⟨s,hs,hg⟩ := h
  obtain ⟨S,hS,hs⟩ := aux s hs
  rwa [← top_le_iff.mp (hg ▸ hs)]

lemma exists_coatom (h : π.FG) (S : π.Sub) (hne : S ≠ ⊤) :
    ∃ T : π.Sub, S ≤ T ∧ IsCoatom T := by
  obtain ⟨T,hST,ht,hm⟩ := zorn_le_nonempty₀ {T | T ≠ ⊤} (by
    intro c hc hd y hy
    exact ⟨sSup c, fun he => hc (h.exists_eq_top ⟨y,hy⟩ hd.directedOn he) rfl,
      fun _ hw => le_sSup hw⟩) S hne
  refine ⟨T,hST,ht,?_⟩
  intro U hU
  exact by_contradiction fun ne => hU.not_ge (hm ne hU.le)

end FG

lemma Irred.fg (h : π.Irred) : π.FG := by
  have := h.nontrivial
  obtain ⟨_,hx⟩ := exists_ne (0 : π)
  exact .of_span_singleton (h.span hx)

lemma Sub.irred_quot (S : π.Sub) (h : IsCoatom S) : (π.quot S).Irred := by
  refine (irred_iff _).mpr ⟨S.nontrivial_quot_iff.mpr h.1, fun T => ?_⟩
  rw [← (comap_injective S.ses.surjective).eq_iff,
    ← (comap_injective S.ses.surjective).eq_iff (a := T) (b := ⊤)]
  rw [comap_top, comap_bot, S.ker_proj]
  have le : S ≤ T.comap S.proj := by simpa using comap_mono S.proj (bot_le (a := T))
  exact or_iff_not_imp_left.mpr fun ne => h.2 _ (lt_of_le_of_ne le (Ne.symm ne))

lemma FG.exists_irred_quot (h : π.FG) (hn : Nontrivial π) :
    ∃ (σ : SmRep G) (f : π.Hom σ), σ.Irred ∧ Function.Surjective f := by
  have := (nontrivial_sub_iff π).mpr hn
  obtain ⟨S,_,hS⟩ := h.exists_coatom ⊥ bot_ne_top
  exact ⟨_,S.proj,S.irred_quot hS,S.ses.surjective⟩

lemma SES.fg {i : π.Hom σ} {p : σ.Hom τ} (h : SES i p)
    (hp : π.FG) (ht : τ.FG) : σ.FG := by
  obtain ⟨s,hs,hs'⟩ := hp
  obtain ⟨t,ht,ht'⟩ := ht
  choose l hl using h.surjective
  refine ⟨_, (hs.image i).union (ht.image l), ?_⟩
  rw [span_union, ← map_span, hs', Sub.map_top, h.range_eq_ker, sup_comm,
    ← Sub.comap_map, map_span, ← Set.image_comp]
  have he : p ∘ l = id := funext hl
  rw [he, Set.image_id, ht', Sub.comap_top]

lemma IsIso.fg_iff (e : π.IsIso σ) : π.FG ↔ σ.FG := by
  obtain ⟨e⟩ := e
  exact ⟨fun h => h.of_surjective (f := e.toHom) e.surjective,
    fun h => h.of_surjective (f := e.symm.toHom) e.symm.surjective⟩

lemma exists_irred_quot_span {x : π} (hx : x ≠ 0) :
    ∃ (S : π.Sub) (y : π.sub S) (σ : SmRep G) (p : (π.sub S).Hom σ),
      S = π.span {x} ∧ S.incl y = x ∧ σ.Irred ∧ Function.Surjective p ∧ p y ≠ 0 := by
  let S := π.span {x}
  let y : π.sub S := ⟨x,π.mem_span_singleton x⟩
  have he : (π.sub S).span {y} = ⊤ := by
    apply Sub.map_injective S.ses.injective
    dsimp only
    rw [map_span, Set.image_singleton, Sub.map_top, S.range_incl]
    rfl
  have hn : Nontrivial (π.sub S) := ⟨y,0,fun e => hx (congrArg Subtype.val e)⟩
  obtain ⟨σ,p,hs,hp⟩ := (FG.of_span_singleton he).exists_irred_quot hn
  refine ⟨S,y,σ,p,rfl,rfl,hs,hp,fun hz => ?_⟩
  exact Hom.ne_zero_of_surjective hp hs.nontrivial
    (Hom.ext_of_span he _ _ (by rintro _ rfl; exact hz))

lemma exists_irred_isSubquotient (π : SmRep G) (hn : Nontrivial π) :
    ∃ σ : SmRep G, σ.Irred ∧ σ.IsSubquotient π := by
  obtain ⟨_,hx⟩ := exists_ne (0 : π)
  obtain ⟨S,_,σ,p,_,_,hs,hp,_⟩ := exists_irred_quot_span hx
  exact ⟨σ,hs,_,S.incl,p,S.ses.injective,hp⟩

end OAI.NumberTheory.Langlands.SmRep
