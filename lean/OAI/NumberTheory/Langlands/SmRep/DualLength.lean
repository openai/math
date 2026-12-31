module

public import OAI.NumberTheory.Langlands.SmRep.Dual
public import OAI.NumberTheory.Langlands.SmRep.ExactOp.ExactOpLength
public import OAI.NumberTheory.Langlands.SmRep.AdmissibleLength

/-!
# Duality on irreducible and finite length admissible representations
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] {π σ : SmRep G}

lemma Irred.of_dual (h : π.dual.Irred) : π.Irred :=
  (exactOp_dual G).irred_of_pos h (fun σ _ => σ.nontrivial_dual_iff.mpr)

lemma Irred.dual (h : π.Irred) (ha : π.Admissible) : π.dual.Irred :=
  .of_dual (ha.isIso_bidual.irred_iff.mp h)

lemma FiniteLength.of_dual (h : π.dual.FiniteLength) : π.FiniteLength :=
  (exactOp_dual G).finiteLength_of_pos h (fun σ _ => σ.nontrivial_dual_iff.mpr)

lemma FiniteLength.dual (h : π.FiniteLength) (ha : π.Admissible) : π.dual.FiniteLength :=
  .of_dual (ha.isIso_bidual.finiteLength_iff.mp h)

lemma Admissible.dual_isSubquotient_iff (hp : π.Admissible) (hs : σ.Admissible) :
    π.dual.IsSubquotient σ.dual ↔ π.IsSubquotient σ :=
  ⟨fun h => (hp.isIso_bidual.isSubquotient_iff hs.isIso_bidual).mpr
    ((exactOp_dual G).subquotient h), (exactOp_dual G).subquotient⟩

lemma Admissible.factors_dual (ha : π.Admissible) :
    π.dual.factors = π.factors.map (fun x => Irr.ofRep x.out.dual) := by
  by_cases h : π.FiniteLength
  · apply (exactOp_dual G).factors_map h
    intro x hx
    rw [Irr.ofRep_eq_irr _ (x.irred.dual (ha.of_mem_factors hx))]
    exact isIso_out _
  · have h' : ¬ π.dual.FiniteLength := fun h' => h h'.of_dual
    rw [factors, dite_eq_right h', factors, dite_eq_right h, Multiset.map_zero]

end OAI.NumberTheory.Langlands.SmRep
