module

public import OAI.NumberTheory.Langlands.SmRep.UnitaryBasic
public import OAI.NumberTheory.Langlands.SmRep.Positive
public import OAI.NumberTheory.Langlands.SmRep.Dual
public import OAI.NumberTheory.Langlands.SmRep.Split

/-!
# Unitarizability, duality and semisimplicity
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

variable {π σ : SmRep G}

open scoped ComplexConjugate

lemma Unitarizable.conjugate (h : π.Unitarizable) : π.conjugate.Unitarizable := by
  obtain ⟨c,hc⟩ := h
  exact ⟨{
    inner := fun x y => conj (c.inner (π.unbar x) (π.unbar y))
    conj_inner_symm := by intro _ _; rw [c.conj_inner_symm]
    re_inner_nonneg := fun _ => c.re_inner_nonneg _
    add_left := by intros; rw [map_add, c.add_left, map_add]
    smul_left := by intros; rw [map_smulₛₗ, c.smul_left, starRingEnd_self_apply, map_mul]
    definite := fun _ hx => (map_eq_zero_iff _ π.unbar.injective).mp
      (c.definite _ (by simpa using hx))
  },fun g x y => congrArg conj (hc g (π.unbar x) (π.unbar y))⟩

lemma unitarizable_conjugate_iff : π.conjugate.Unitarizable ↔ π.Unitarizable :=
  ⟨fun h => π.conjugateConjugate.unitarizable_iff.mp h.conjugate, .conjugate⟩

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

lemma Hom.Positive.bijective {f : π.conjugate.Hom π.dual} (h : f.Positive)
    (ha : π.Admissible) : Function.Bijective f :=
  f.bijective_of_injective_flip ha h.injective h.flip_injective

namespace Unitarizable

lemma conjugate_dual (h : π.Unitarizable) (ha : π.Admissible) :
    π.conjugate.IsIso π.dual := by
  obtain ⟨f,hf⟩ := h.positive
  exact (f.ofBijective (hf.bijective ha)).isIso

lemma dual (h : π.Unitarizable) (ha : π.Admissible) : π.dual.Unitarizable :=
  (h.conjugate_dual ha).unitarizable_iff.mp h.conjugate

/-- Admissible subrepresentation of a unitary representation splits,
by restricting the invariant form. -/
lemma retract (h : π.Unitarizable) (ha : σ.Admissible) {i : σ.Hom π}
    (hi : Function.Injective i) : ∃ r : π.Hom σ, Function.LeftInverse r i := by
  obtain ⟨f,hf⟩ := h.positive
  let e := Hom.ofBijective _ ((hf.comp hi).bijective ha)
  let r := e.symm.toHom.comp (i.dual.comp f)
  exact ⟨σ.conjugateConjugate.toHom.comp
    (r.conjugate.comp π.conjugateConjugate.symm.toHom),
    fun x => congrArg σ.unbar (e.symm_apply_apply (σ.bar x))⟩

lemma semisimple (h : π.Unitarizable) (ha : π.Admissible) : π.Semisimple :=
  .of_retract (fun hi => h.retract (ha.of_injective hi) hi)

lemma of_subquotient (h : π.Unitarizable) (ha : π.Admissible)
    (hs : σ.IsSubquotient π) : σ.Unitarizable := by
  obtain ⟨i,hi⟩ := (h.semisimple ha).exists_injective hs
  exact h.of_injective i hi

end Unitarizable

end OAI.NumberTheory.Langlands.SmRep
