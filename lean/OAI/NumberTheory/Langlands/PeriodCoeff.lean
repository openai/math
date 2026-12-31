module

public import OAI.NumberTheory.Langlands.PeriodBaseChange
public import OAI.NumberTheory.Langlands.PeriodOps
public import OAI.NumberTheory.Langlands.FRep.Labels

/-!
# Coefficient change and periods with conditions

The base change and scalar restriction theorems extend to filtered de Rham
periods and Frobenius-fixed crystalline periods.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped TensorProduct

private theorem coeff_eq {k E X : Type} [Field k] [Field E] [Algebra k E]
    [AddCommGroup X] [Module k X] {x y : E ⊗[k] X} :
    x = y ↔ ∀ D, TensorBase.coeff D x = TensorBase.coeff D y :=
  ⟨fun h _ => by rw [h], TensorBase.coeff_ext⟩

variable [PeriodRings] {p : ℕ} [Fact p.Prime]
    {E L : Type} [Field E] [Field L] [Algebra ℚ_[p] E] [Algebra ℚ_[p] L]
    [Algebra E L] [IsScalarTower ℚ_[p] E L]

theorem PT.mem_fil_iff {X : Type} [AddCommGroup X] [Module E X]
    {n : ℤ} (x : PT ℚ_[p] E X (BdR p)) :
    x ∈ fil p E X n ↔ PT.map LinearMap.id (BdR.fil p n).mkQ x = 0 :=
  (exact_right E X (LinearMap.exact_subtype_mkQ (BdR.fil p n)) x).symm

namespace FRep

variable {G : Type} [Group G]

section Extend

variable (X : FRep E G) (i : G →* Gp p)

theorem baseChange_mem_DCrisFixed (x : L ⊗[E] PT ℚ_[p] E X (BCris p)) :
    X.baseChangePT L x ∈ (X.baseChange L).DCrisFixed i ↔
      x ∈ (X.DCrisFixed i).baseChange L := by
  have h : PT.crisPhi p L (X.baseChange L) (X.baseChangePT L x) =
      X.baseChangePT L ((PT.crisPhi p E X).baseChange L x) :=
    PT.map_right_baseChange _ _
  rw [mem_DCrisFixed, h, EmbeddingLike.apply_eq_iff_eq]
  rw [baseChange_mem_periods, coeff_eq]
  simp only [TensorBase.mem_baseChange, mem_DCrisFixed, forall_and, TensorBase.coeff_naturality]

theorem baseChange_mem_fil (n : ℤ) (x : L ⊗[E] PT ℚ_[p] E X (BdR p)) :
    X.baseChangePT L x ∈ PT.fil p L (X.baseChange L) n ↔
      x ∈ (PT.fil p E X n).baseChange L := by
  rw [PT.mem_fil_iff, PT.map_right_baseChange, LinearEquiv.map_eq_zero_iff, coeff_eq]
  simp only [TensorBase.mem_baseChange, PT.mem_fil_iff, TensorBase.coeff_naturality, map_zero]

theorem baseChange_mem_DdRFil (n : ℤ) (x : L ⊗[E] PT ℚ_[p] E X (BdR p)) :
    X.baseChangePT L x ∈ (X.baseChange L).DdRFil i n ↔
      x ∈ (X.DdRFil i n).baseChange L := by
  simp only [DdRFil, Submodule.mem_inf, DdR, baseChange_mem_periods, baseChange_mem_fil,
    TensorBase.mem_baseChange, forall_and]

variable (L)

/-- Coefficient extension for Frobenius-fixed periods. -/
def baseChangeDCrisFixed :
    L ⊗[E] X.DCrisFixed i ≃ₗ[L] (X.baseChange L).DCrisFixed i :=
  X.baseChangePTSub (X.baseChange_mem_DCrisFixed i)

/-- Coefficient extension for filtered periods. -/
def baseChangeDdRFil (n : ℤ) :
    L ⊗[E] X.DdRFil i n ≃ₗ[L] (X.baseChange L).DdRFil i n :=
  X.baseChangePTSub (X.baseChange_mem_DdRFil i n)

variable (τ : fixedBase i →ₐ[ℚ_[p]] E)

local notation "τ'" => AlgHom.comp (IsScalarTower.toAlgHom ℚ_[p] E L) τ

theorem baseChange_mem_DdRFiber (x : L ⊗[E] PT ℚ_[p] E X (BdR p)) :
    X.baseChangePT L x ∈ (X.baseChange L).DdRFiber i τ' ↔
      x ∈ (X.DdRFiber i τ).baseChange L := by
  have h a : PT.rmul ℚ_[p] L (X.baseChange L) a (X.baseChangePT L x) =
      X.baseChangePT L ((PT.rmul ℚ_[p] E X a).baseChange L x) :=
    PT.map_right_baseChange _ _
  have ht (a) : τ' a • X.baseChangePT L x = X.baseChangePT L (τ a • x) := by
    rw [← map_smul]
    congr 1
    exact algebraMap_smul L _ _
  simp only [DdRFiber, Submodule.mem_inf, DdR, baseChange_mem_periods,
    TensorBase.mem_baseChange, forall_and, PT.fiber, Submodule.mem_mk, AddSubmonoid.mem_mk,
    AddSubsemigroup.mem_mk, Set.mem_ofPred_eq,
    h, ht, EmbeddingLike.apply_eq_iff_eq]
  refine and_congr Iff.rfl ?_
  conv_rhs => rw [forall_comm]
  refine forall_congr' fun a => ?_
  rw [coeff_eq]
  simp only [TensorBase.coeff_naturality, map_smul]

theorem dimDdRFil_baseChange (n : ℤ) :
    (X.baseChange L).dimDdRFil i τ' n = X.dimDdRFil i τ n := by
  let e := X.baseChangePTSub (P := X.DdRFiber i τ ⊓ X.DdRFil i n)
    (Q := (X.baseChange L).DdRFiber i τ' ⊓ (X.baseChange L).DdRFil i n) (fun x => by
      simp only [Submodule.mem_inf, baseChange_mem_DdRFiber, baseChange_mem_DdRFil,
        TensorBase.mem_baseChange, forall_and])
  exact e.finrank_eq.symm.trans Module.finrank_baseChange

theorem htLabels_baseChange :
    (X.baseChange L).htLabels i τ' = X.htLabels i τ := by
  simp only [htLabels, dimDdRFil_baseChange]

end Extend

section Restrict

variable [FiniteDimensional E L] (X : FRep L G) (i : G →* Gp p)

theorem restrict_mem_DCrisFixed (x : PT ℚ_[p] E (X.restrictScalars E) (BCris p)) :
    X.restrictPT E x ∈ X.DCrisFixed i ↔
      x ∈ (X.restrictScalars E).DCrisFixed i := by
  have h : PT.crisPhi p L X (X.restrictPT E x) =
      X.restrictPT E (PT.crisPhi p E (X.restrictScalars E) x) :=
    (PT.restrict_map_right (X := X) _ _).symm
  rw [mem_DCrisFixed, h, EmbeddingLike.apply_eq_iff_eq, restrict_mem_periods, mem_DCrisFixed]

theorem restrict_mem_fil (n : ℤ) (x : PT ℚ_[p] E (X.restrictScalars E) (BdR p)) :
    X.restrictPT E x ∈ PT.fil p L X n ↔ x ∈ PT.fil p E (X.restrictScalars E) n := by
  rw [PT.mem_fil_iff, PT.mem_fil_iff, ← PT.restrict_map_right, LinearEquiv.map_eq_zero_iff]

theorem restrict_mem_DdRFil (n : ℤ) (x : PT ℚ_[p] E (X.restrictScalars E) (BdR p)) :
    X.restrictPT E x ∈ X.DdRFil i n ↔ x ∈ (X.restrictScalars E).DdRFil i n := by
  simp only [DdRFil, Submodule.mem_inf, DdR, restrict_mem_periods, restrict_mem_fil]

variable (E)

/-- Coefficient restriction for Frobenius-fixed periods. -/
def restrictDCrisFixed :
    (X.restrictScalars E).DCrisFixed i ≃ₗ[E] X.DCrisFixed i :=
  X.restrictPTSub (X.restrict_mem_DCrisFixed i)

/-- Coefficient restriction for filtered periods. -/
def restrictDdRFil (n : ℤ) :
    (X.restrictScalars E).DdRFil i n ≃ₗ[E] X.DdRFil i n :=
  X.restrictPTSub (X.restrict_mem_DdRFil i n)

end Restrict
end FRep
end OAI.NumberTheory.Langlands
