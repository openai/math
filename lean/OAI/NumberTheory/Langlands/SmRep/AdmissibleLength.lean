module

public import OAI.NumberTheory.Langlands.SmRep.Admissible
public import OAI.NumberTheory.Langlands.SmRep.Length
public import OAI.NumberTheory.Langlands.SmRep.FG

/-!
# Admissibility and finite length
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

open Topology.Langlands

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

variable {π σ τ ν : SmRep G}

lemma FiniteLength.fg (h : π.FiniteLength) : π.FG :=
  h.induction (P := FG)
    (fun _ => FG.of_subsingleton) (fun _ => Irred.fg) (fun e _ => e.fg)

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

lemma Admissible.subquotient (h : π.Admissible) (hs : σ.IsSubquotient π) :
    σ.Admissible := by
  obtain ⟨_,_,_,hi,hp⟩ := hs
  exact (h.of_injective hi).of_surjective hp

lemma Admissible.of_mem_factors (h : π.Admissible) {x : Irr G} (hx : x ∈ π.factors) :
    x.out.Admissible :=
  h.subquotient (isSubquotient_of_mem_factors hx)

lemma FiniteLength.admissible_iff (h : π.FiniteLength) :
    π.Admissible ↔ ∀ x ∈ π.factors, x.out.Admissible :=
  ⟨fun hp _ => hp.of_mem_factors, h.induction_factors (P := Admissible)
    (fun _ _ => .of_finite) (fun e => e.admissible) (fun e _ => e.admissible)⟩

lemma FiniteLength.admissible (h : π.FiniteLength)
    (hall : ∀ σ : SmRep G, σ.Irred → σ.Admissible) : π.Admissible :=
  h.admissible_iff.mpr fun x _ => hall _ x.irred

omit [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] in
lemma IsSubquotient.fixed_nontrivial (h : π.IsSubquotient σ) {K : Subgroup G}
    (hK : IsCO K) (hp : Nontrivial (π.fixed K)) : Nontrivial (σ.fixed K) := by
  obtain ⟨_,i,p,hi,hs⟩ := h
  have := (p.fixed_surjective hs hK.isCompact).nontrivial
  exact (i.fixed_injective hi _).nontrivial

lemma Admissible.finiteLength_of_fixed (h : π.Admissible)
    {K : Subgroup G} (hK : IsCO K)
    (hdet : ∀ σ : SmRep G, σ.IsSubquotient π → σ.Irred → Nontrivial (σ.fixed K)) :
    π.FiniteLength := by
  apply FiniteLength.of_measure π (fun σ => Module.finrank ℂ (σ.fixed K))
  · intro σ hs hn
    obtain ⟨τ,ht,hq⟩ := exists_irred_isSubquotient σ hn
    have := hq.fixed_nontrivial hK (hdet τ (hq.trans hs) ht)
    have := (h.subquotient hs) K hK.isOpen
    exact Module.finrank_pos
  · intro _ _ _ _ _ e hs
    exact (e.finrank_fixed_eq (h.subquotient hs) hK).ge

lemma exists_fixed_nontrivial_on {ι : Type*} [Finite ι] (A : ι → SmRep G)
    (ha : ∀ i, Nontrivial (A i)) :
    ∃ K : Subgroup G, IsCO K ∧ ∀ i, Nontrivial ((A i).fixed K) := by
  choose x hx using fun i => exists_ne (0 : A i)
  have he : ∀ᶠ g in 𝓝 (1 : G), ∀ i, (A i).ρ g (x i) = x i :=
    eventually_all.mpr fun i => (A i).smooth _
  obtain ⟨K,hK,h⟩ := exists_isCO_le he
  exact ⟨K,hK,fun i => ⟨⟨x i,fun _ hg => h hg i⟩,0,fun e => hx i (congrArg Subtype.val e)⟩⟩

lemma exists_fixed_nontrivial_of_finite
    (hf : {x : Irr G | x.out.IsSubquotient π}.Finite) :
    ∃ K : Subgroup G, IsCO K ∧
      ∀ σ : SmRep G, σ.IsSubquotient π → σ.Irred → Nontrivial (σ.fixed K) := by
  have := hf.to_subtype
  obtain ⟨K,hK,h⟩ := exists_fixed_nontrivial_on
    (fun x : {x : Irr G | x.out.IsSubquotient π} => x.val.out)
    (fun x => x.val.irred.nontrivial)
  refine ⟨K,hK,fun σ hs hi => ?_⟩
  have hq : (σ.irr hi).out.IsSubquotient σ := σ.isIso_out.symm.isSubquotient
  exact hq.fixed_nontrivial hK (h ⟨_, hq.trans hs⟩)

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] in
lemma FiniteLength.finite_isSubquotient (h : π.FiniteLength) :
    {x : Irr G | x.out.IsSubquotient π}.Finite := by
  classical
  simp_rw [← h.mem_factors]
  exact π.factors.toFinset.finite_toSet.subset (fun _ hx => Multiset.mem_toFinset.mpr hx)

lemma Admissible.finiteLength_iff (h : π.Admissible) :
    π.FiniteLength ↔ {x : Irr G | x.out.IsSubquotient π}.Finite := by
  refine ⟨FiniteLength.finite_isSubquotient,fun hf => ?_⟩
  obtain ⟨_,hK,hdet⟩ := exists_fixed_nontrivial_of_finite hf
  exact h.finiteLength_of_fixed hK hdet

end OAI.NumberTheory.Langlands.SmRep
