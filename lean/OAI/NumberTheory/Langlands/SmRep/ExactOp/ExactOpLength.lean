module

public import OAI.NumberTheory.Langlands.SmRep.ExactOp
public import OAI.NumberTheory.Langlands.SmRep.Length

/-!
# Exact operations and finite length
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

namespace ExactOp

variable {π σ τ : SmRep G} {F : SmRep G → SmRep H} (h : ExactOp F)
include h

lemma finiteLength_iff (hp : π.FiniteLength) :
    (F π).FiniteLength ↔ ∀ x ∈ π.factors, (F x.out).FiniteLength := by
  constructor
  · intro hF x hx
    exact (h.subquotient (hp.mem_factors.mp hx)).finiteLength hF
  intro hx
  refine hp.induction_factors (P := fun π => (F π).FiniteLength)
    (fun _ hz => .of_subsingleton (h.zero hz))
    (fun e => (h.iso e).finiteLength_iff.mp) ?_ hx
  intro π σ τ i p e _ l r
  rcases h.ses e with ⟨_,_,t⟩ | ⟨_,_,t⟩
  · exact t.finiteLength l r
  · exact t.finiteLength r l

lemma finiteLength (hirr : ∀ π : SmRep G, π.Irred → (F π).FiniteLength)
    (hp : π.FiniteLength) : (F π).FiniteLength :=
  (h.finiteLength_iff hp).mpr (fun x _ => hirr _ x.irred)

lemma ses_factors {i : π.Hom σ} {p : σ.Hom τ} (e : SES i p) (hs : (F σ).FiniteLength) :
    (F σ).factors = (F π).factors + (F τ).factors := by
  rcases h.ses e with ⟨_,_,t⟩ | ⟨_,_,t⟩
  · exact t.factors hs
  · rw [t.factors hs, add_comm]

lemma factors (hp : π.FiniteLength) (hf : (F π).FiniteLength) :
    (F π).factors = π.factors.bind fun x => (F x.out).factors := by
  have he := hp.eq_sum_factors (fun π => (F π).factors)
    (fun _ hz => factors_of_subsingleton (h.zero hz))
    (fun e => (h.iso e).factors_eq)
    (fun e hs => h.ses_factors e ((h.subquotient hs).finiteLength hf))
  exact he

lemma mem_factors (hp : π.FiniteLength) (hf : (F π).FiniteLength) {y : Irr H} :
    y ∈ (F π).factors ↔ ∃ x ∈ π.factors, y ∈ (F x.out).factors := by
  rw [h.factors hp hf, Multiset.mem_bind]

lemma factors_map (hp : π.FiniteLength) (f : Irr G → Irr H)
    (he : ∀ x ∈ π.factors, (F x.out).IsIso (f x).out) :
    (F π).factors = π.factors.map f := by
  have hf := (h.finiteLength_iff hp).mpr fun x hx =>
    (he x hx).finiteLength_iff.mpr (f x).irred.finiteLength
  rw [h.factors hp hf, ← Multiset.bind_singleton]
  exact Multiset.bind_congr fun x hx => factors_singleton_iff.mpr (he x hx)

lemma finiteLength_of_pos (hf : (F π).FiniteLength)
    (hpos : ∀ σ : SmRep G, σ.IsSubquotient π → Nontrivial σ → Nontrivial (F σ)) :
    π.FiniteLength := by
  apply FiniteLength.of_measure π (fun σ => (F σ).factors.card)
  · intro σ hs hn
    exact ((h.subquotient hs).finiteLength hf).card_factors_pos.mpr (hpos σ hs hn)
  · intro _ _ _ _ _ e hs
    rw [h.ses_factors e ((h.subquotient hs).finiteLength hf), Multiset.card_add]

lemma irred_of_pos (hf : (F π).Irred)
    (hpos : ∀ σ : SmRep G, σ.IsSubquotient π → Nontrivial σ → Nontrivial (F σ)) :
    π.Irred := by
  have hn : Nontrivial π :=
    not_subsingleton_iff_nontrivial.mp (fun hz => hf.not_subsingleton (h.zero hz))
  by_contra hp
  obtain ⟨σ,τ,_,_,e,hs,ht⟩ := exists_ses_of_not_irred hn hp
  have hs' := hpos σ e.isSubquotient_left hs
  have ht' := hpos τ e.isSubquotient_right ht
  rcases h.ses e with ⟨_,_,t⟩ | ⟨_,_,t⟩
  · rcases t.of_irred hf with ⟨_,hz⟩ | ⟨hz,_⟩ <;> exact not_subsingleton _ hz
  · rcases t.of_irred hf with ⟨_,hz⟩ | ⟨hz,_⟩ <;> exact not_subsingleton _ hz

end ExactOp

end OAI.NumberTheory.Langlands.SmRep
