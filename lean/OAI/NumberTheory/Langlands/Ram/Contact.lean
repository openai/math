module

public import Mathlib.FieldTheory.Galois.Notation
public import OAI.NumberTheory.Langlands.Ram.Pair
import OAI.NumberTheory.Langlands.NormOnAlgebraicClosure

/-!
# Galois contact
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Ram

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {L : Type} [NontriviallyNormedField L] [IsUltrametricDist L] [Algebra K L]

/-- Galois contact in K units. -/
@[expose] def contact (σ : Gal(L/K)) : WithTop ℝ :=
  pair K σ id

/-- Contact with the value at the identity replaced by zero. -/
@[expose] def contactR (σ : Gal(L/K)) : ℝ := (contact σ).untopD 0

lemma contact_nonneg (σ : Gal(L/K)) : 0 ≤ contact σ := pair_nonneg _ _ _

@[simp] lemma contact_one : contact (1 : Gal(L/K)) = ⊤ := pair_self _ _

@[simp] lemma contact_eq_top {σ : Gal(L/K)} : contact σ = ⊤ ↔ σ = 1 :=
  pair_eq_top_iff K (g := 1) (f := σ)

@[simp] lemma contactR_one : contactR (1 : Gal(L/K)) = 0 := by simp [contactR]

lemma coe_contactR {σ : Gal(L/K)} (h : σ ≠ 1) :
    (contactR σ : WithTop ℝ) = contact σ :=
  by
    unfold contactR
    have hn := mt (contact_eq_top (σ := σ)).mp h
    cases e : contact σ with
    | top => exact False.elim (hn e)
    | coe => rfl

lemma contactR_nonneg (σ : Gal(L/K)) : 0 ≤ contactR σ := by
  obtain rfl | h := eq_or_ne σ 1
  · simp
  rw [← WithTop.coe_nonneg, coe_contactR h]
  exact contact_nonneg _

variable [LocalFld L] [NormSMulClass K L]

omit [IsUltrametricDist K] [IsUltrametricDist L] in
theorem isometry (σ : Gal(L/K)) : Isometry σ :=
  have := LocalFld.finiteDimensional K L
  isometry_of_isAlgebraic σ.toAlgHom

omit [IsUltrametricDist K] [IsUltrametricDist L] in
theorem norm_apply (σ : Gal(L/K)) (x : L) : ‖σ x‖ = ‖x‖ :=
  (isometry σ).norm_map_of_map_zero (map_zero σ) x

lemma contact_le_depth (σ : Gal(L/K)) (x : integers L) :
    contact σ ≤ depth K (σ x - x) := by
  apply pair_le_depth_of_nonneg K x
  apply le_trans _ (min_le_depth_sub _ _ _)
  rw [le_min_iff, depth_nonneg, depth_nonneg, norm_apply]
  exact ⟨x.prop, x.prop⟩

lemma le_contact_iff {d : WithTop ℝ} {σ : Gal(L/K)} :
    d ≤ contact σ ↔ ∀ x : integers L, d ≤ depth K (σ x - x) :=
  ⟨fun h x ↦ h.trans (contact_le_depth σ x), le_pair K (f := σ) (g := id)⟩

lemma pair_mul_left (σ τ υ : Gal(L/K)) :
    pair K ⇑(σ * τ) ⇑(σ * υ) = pair K τ υ :=
  pair_comp_isometry _ _ _ (isometry σ)

lemma le_pair_mul_right (σ τ υ : Gal(L/K)) :
    pair K σ τ ≤ pair K ⇑(σ * υ) ⇑(τ * υ) :=
  pair_le_pair_comp _ _ _ (k := υ) fun _ h ↦ by
    rw [SetLike.mem_coe, mem_integers, norm_apply]
    exact h

lemma pair_mul_right (σ τ υ : Gal(L/K)) :
    pair K ⇑(σ * υ) ⇑(τ * υ) = pair K σ τ :=
  le_antisymm (by simpa using le_pair_mul_right (σ * υ) (τ * υ) υ⁻¹)
    (le_pair_mul_right ..)

lemma contact_mul_inv (σ τ : Gal(L/K)) :
    contact (σ * τ⁻¹) = pair K σ τ := by
  rw [← pair_mul_right σ τ τ⁻¹, mul_inv_cancel]
  rfl

lemma contact_inv_mul (σ τ : Gal(L/K)) :
    contact (σ⁻¹ * τ) = pair K σ τ := by
  rw [pair_comm, ← pair_mul_left σ⁻¹ τ σ, inv_mul_cancel]
  rfl

@[simp] lemma contact_inv (σ : Gal(L/K)) :
    contact σ⁻¹ = contact σ := by
  rw [← mul_one σ⁻¹, contact_inv_mul]
  rfl

lemma min_le_contact_mul (σ τ : Gal(L/K)) :
    min (contact σ) (contact τ) ≤ contact (σ * τ) := by
  have h : pair K ⇑(σ * τ) τ = contact σ := by
    rw [← contact_mul_inv, mul_inv_cancel_right]
  rw [← h]
  exact min_le_pair _ _ _ _

lemma contact_conj (σ τ : Gal(L/K)) :
    contact (σ * τ * σ⁻¹) = contact τ := by
  rw [contact_mul_inv, pair_comm, ← contact_inv_mul, inv_mul_cancel_left]

end OAI.NumberTheory.Langlands.Ram
