module

public import OAI.RingTheory.LogValuation.FiniteGeneration
public import OAI.RingTheory.LogValuation.GradedResidue

/-!
# Residue transcendence degree

The decomposition
`rationalRank` + residue transcendence degree = associated graded transcendence degree.
Also, for Abhyankar valuations on function fields, finite generation
of the residue extension and of the graded algebra over the residue field.
-/

@[expose] public section

open Function Set

open OAI.RingTheory.Dimension

namespace OAI.RingTheory.LogValuation

variable {K Γ ι : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  (v : LogValuation K Γ) {x : ι → K}

private lemma proportional {d} {a b : v.AssociatedGraded} (ha : v.grading.HasDegree d a)
    (hb : v.grading.HasDegree d b) (hn : b ≠ 0) : ∃ c : v.Residue, a = c • b :=
  (v.graded_proportional ha hb hn).imp fun _ => Eq.symm

lemma linearIndependent_residue_iff :
    LinearIndependent v.Residue (v.principalSymbol ∘ x) ↔ (∀ i, x i ≠ 0) ∧ Injective (v.value ∘ x) := by
  constructor
  · intro h
    exact ⟨fun i => by simpa using h.ne_zero i, v.grading.injective_of_linearIndependent
      v.proportional (fun i => v.hasDegree_principalSymbol _) h⟩
  · rintro ⟨hne, hinj⟩
    exact v.grading.linearIndependent_of_injective _ (fun i => v.hasDegree_principalSymbol _)
      (fun i => by simpa using hne i) hinj

lemma algebraicIndependent_residue_iff :
    AlgebraicIndependent v.Residue (v.principalSymbol ∘ x) ↔ LinearIndependent ℤ (v.value ∘ x) := by
  constructor
  · intro h
    rw [← linearIndependent_nat_iff]
    exact v.grading.linearIndependent_nat_of_algebraicIndependent v.proportional
      (fun i => v.hasDegree_principalSymbol _) h
  · intro h
    apply v.grading.algebraicIndependent _ (fun i => v.hasDegree_principalSymbol _) _ h
    intro i hi
    exact h.ne_zero i (by simp [value, v.principalSymbol_eq_zero.mp hi])

lemma enatTrdeg_residue_graded : enatTrdeg v.Residue v.AssociatedGraded = v.rationalRank := by
  apply le_antisymm _ (v.rationalRank_le_enatTrdeg_graded_base _)
  obtain ⟨s, hs⟩ := v.exists_isTranscendenceBasis_principalSymbol v.Residue
  exact (enatTrdeg_eq_card hs).le.trans (v.card_le_rationalRank (v.algebraicIndependent_residue_iff.mp hs.1))

section

variable (k : Type*) [Field k] [Algebra k K] [v.Trivial k]

lemma rationalRank_add_enatTrdeg_residue :
    v.rationalRank + enatTrdeg k v.Residue = enatTrdeg k v.AssociatedGraded := by
  rw [add_comm, ← v.enatTrdeg_residue_graded, enatTrdeg_add_eq]

lemma rationalRank_add_enatTrdeg_residue_le : v.rationalRank + enatTrdeg k v.Residue ≤ enatTrdeg k K := by
  rw [v.rationalRank_add_enatTrdeg_residue]
  exact v.enatTrdeg_graded_le k

lemma isAbhyankar_iff_rationalRank_add :
    v.IsAbhyankar k ↔ v.rationalRank + enatTrdeg k v.Residue = enatTrdeg k K := by
  rw [v.rationalRank_add_enatTrdeg_residue]
  rfl

lemma enatTrdeg_residue_le : enatTrdeg k v.Residue ≤ enatTrdeg k K :=
  le_add_self.trans (v.rationalRank_add_enatTrdeg_residue_le k)

variable {k}

lemma enatTrdeg_residue_lt (h : ¬ v.Trivial K) (hfin : enatTrdeg k K < ⊤) :
    enatTrdeg k v.Residue < enatTrdeg k K :=
  (ENat.lt_add_left ((v.enatTrdeg_residue_le k).trans_lt hfin).ne
    (pos_iff_ne_zero.mpr (v.trivial_iff_rationalRank_zero.not.mp h))).trans_le
      (v.rationalRank_add_enatTrdeg_residue_le k)

lemma algebraicIndependent_principalSymbol_sum {τ : Type*} {y : τ → K}
    (hx : LinearIndependent ℤ (v.value ∘ x)) (hy : AlgebraicIndependent k (v.residue ∘ y)) :
    AlgebraicIndependent k (v.principalSymbol ∘ Sum.elim x y) := by
  have e : v.principalSymbol ∘ Sum.elim x y =
      Sum.elim (v.principalSymbol ∘ x) (algebraMap v.Residue v.AssociatedGraded ∘ v.residue ∘ y) := by
    funext i
    cases i with
    | inl => rfl
    | inr j =>
      change v.principalSymbol (y j) = algebraMap v.Residue v.AssociatedGraded (v.residue (y j))
      rw [v.algebraMap_graded_residue, v.initialForm_eq_principalSymbol (v.residue_ne_zero_iff.mp (hy.ne_zero j))]
  rw [e]
  exact hy.sumElim_comp (v.algebraicIndependent_residue_iff.mpr hx)

end

/-- Generation by symbols whose values span the value group (also including
symbols of inverses). -/
lemma eq_top_of_span_value (T : Subalgebra v.Residue v.AssociatedGraded)
    (hm : ∀ i, v.principalSymbol (x i) ∈ T)
    (hi : ∀ i, v.principalSymbol ((x i)⁻¹) ∈ T)
    (h : Submodule.span ℤ (range (v.value ∘ x)) = v.valueGroup) : T = ⊤ := by
  have key (d) (hd : d ∈ v.valueGroup) :
      ∃ a : K, a ≠ 0 ∧ v.value a = d ∧ v.principalSymbol a ∈ T ∧ v.principalSymbol (a⁻¹) ∈ T := by
    have one : ∃ a, a ≠ 0 ∧ v.value a = 0 ∧ v.principalSymbol a ∈ T ∧ v.principalSymbol (a⁻¹) ∈ T :=
      ⟨1, by simp⟩
    change d ∈ v.valueGroup.toAddSubgroup at hd
    rw [← h, Submodule.span_int_eq_addSubgroupClosure] at hd
    induction hd using AddSubgroup.closure_induction with
    | mem _ hd =>
      obtain ⟨i, rfl⟩ := hd
      by_cases hn : x i = 0
      · simpa [hn] using one
      · exact ⟨_, hn, rfl, hm i, hi i⟩
    | zero => exact one
    | add d e _ _ hd he =>
      obtain ⟨a, ha, rfl, ha₁, ha₂⟩ := hd
      obtain ⟨b, hb, rfl, hb₁, hb₂⟩ := he
      refine ⟨_, mul_ne_zero ha hb, v.value_mul ha hb, ?_, ?_⟩
      · rw [map_mul]; exact mul_mem ha₁ hb₁
      · rw [mul_inv, map_mul]; exact mul_mem ha₂ hb₂
    | neg d _ hd =>
      obtain ⟨a, ha, rfl, ha₁, ha₂⟩ := hd
      exact ⟨_, inv_ne_zero ha, v.value_inv a, ha₂, by rwa [inv_inv]⟩
  apply top_unique
  rw [← v.adjoin_range_principalSymbol, Algebra.adjoin_le_iff]
  rintro _ ⟨y, rfl⟩
  obtain ⟨a, ha, e, hma, _⟩ := key _ (v.value_mem_valueGroup y)
  obtain ⟨c, hc⟩ := v.graded_proportional (v.hasDegree_principalSymbol y)
    (e ▸ v.hasDegree_principalSymbol a) (by simpa)
  exact hc ▸ T.smul_mem hma c

lemma adjoin_principalSymbol (h : Submodule.span ℤ (range (v.value ∘ x)) = v.valueGroup) :
    Algebra.adjoin v.Residue (range (v.principalSymbol ∘ x) ∪
      range (fun i => v.principalSymbol ((x i)⁻¹))) = ⊤ :=
  v.eq_top_of_span_value _
    (fun i => Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩))
    (fun i => Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)) h

lemma span_value_of_basis (b : Module.Basis ι ℤ v.valueGroup)
    (h : ∀ i, v (x i) = ↑(b i : Γ)) :
    Submodule.span ℤ (range (v.value ∘ x)) = v.valueGroup := by
  have e : v.value ∘ x = v.valueGroup.subtype ∘ b :=
    funext fun i => v.value_eq (h i)
  rw [e, range_comp, ← Submodule.map_span, b.span_eq,
    Submodule.map_top, Submodule.range_subtype]

lemma finiteType_residue_graded (h : v.valueGroup.FG) :
    Algebra.FiniteType v.Residue v.AssociatedGraded := by
  obtain ⟨_n, b, _x, _, hx⟩ := v.exists_basis_valueGroup_apply h
  constructor
  exact Subalgebra.fg_def.mpr ⟨_, (finite_range _).union (finite_range _),
    v.adjoin_principalSymbol (v.span_value_of_basis b hx)⟩

variable {k : Type*} [Field k] [Algebra k K] [v.Trivial k]

lemma essFiniteType_residue_of_essFiniteType (h : Algebra.EssFiniteType k (FractionRing v.AssociatedGraded)) :
    Algebra.EssFiniteType k v.Residue :=
  essFiniteType_of_field_embedding
    ((IsScalarTower.toAlgHom k v.AssociatedGraded (FractionRing v.AssociatedGraded)).comp
    (IsScalarTower.toAlgHom k v.Residue v.AssociatedGraded))

lemma essFiniteType_graded_of_essFiniteType (h : Algebra.EssFiniteType k (FractionRing v.AssociatedGraded)) :
    Algebra.EssFiniteType k v.AssociatedGraded :=
  have := v.essFiniteType_residue_of_essFiniteType h
  have := v.finiteType_residue_graded (v.fg_valueGroup_of_essFiniteType h)
  .comp k v.Residue v.AssociatedGraded

namespace IsAbhyankar

variable {v} (hv : v.IsAbhyankar k)
include hv

lemma rationalRank_add_enatTrdeg_residue : v.rationalRank + enatTrdeg k v.Residue = enatTrdeg k K :=
  (v.isAbhyankar_iff_rationalRank_add k).mp hv

variable [Algebra.EssFiniteType k K]

lemma essFiniteType_residue : Algebra.EssFiniteType k v.Residue :=
  v.essFiniteType_residue_of_essFiniteType hv.essFiniteType_fractionRing_graded

lemma essFiniteType_graded : Algebra.EssFiniteType k v.AssociatedGraded :=
  v.essFiniteType_graded_of_essFiniteType hv.essFiniteType_fractionRing_graded

end IsAbhyankar

end OAI.RingTheory.LogValuation
