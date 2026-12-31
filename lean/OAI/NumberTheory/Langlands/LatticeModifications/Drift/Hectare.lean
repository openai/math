module

public import OAI.NumberTheory.Langlands.LatticeModifications.Drift.Tray

/-! Bound on total tray area. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Drift

open FieldSetup Wall

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {B : Shape (l.roster Unit)}
  {T : Tray l B} {race : Finset B.Coast} {V : Set (Offset S.n F)}

def hectares (race : Finset B.Coast) :=
  ∑ y ∈ race, 1 / (l.roster Unit).Haar.real y.stab

private lemma fee {J D : Type*} [Group J] [TopologicalSpace J] [MulAction Jᵐᵒᵖ D]
    (P : Plaques J D) {U} (h : U ∈ P.large) :
    P.μ U ≤ 1 := by
  have k := P.alg.compl_mem h
  rw [← P.total, ← Set.union_compl_self U,P.add h k disjoint_compl_right]
  exact le_add_of_nonneg_right (P.nonneg k)

lemma Tray.Spaced.hectares [HaveLocale] (h : T.Spaced race V) :
    (∑ i, (T.foot i).area) ∈ Set.Icc 0 (hectares race) := by
  let := (l.setting Unit).action
  rw [h.area_sum]
  exact ⟨Finset.sum_nonneg fun y _ => div_nonneg
      ((l.setting Unit).plaques.nonneg (T.labels_large y)) MeasureTheory.measureReal_nonneg,
    Finset.sum_le_sum fun y _ =>
      div_le_div_of_nonneg_right (fee _ (T.labels_large y)) MeasureTheory.measureReal_nonneg⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Drift
