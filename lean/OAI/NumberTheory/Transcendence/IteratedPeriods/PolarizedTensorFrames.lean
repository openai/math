module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedTensorAlgebra
public import OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrames
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.RJordan

/-! Tensor products of polarized flags, with the induced frame, metric, and opposite filtration. -/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open MumfordTate.Spec Matrix Groups
open PolarizedFlagFrame (mem_standardFiltration single_mem_standardFiltration)
open scoped Kronecker

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
variable {p : m → ℤ} {q : n → ℤ}
variable {P : Pairing m} {Q : Pairing n} {F : Filtration m} {G : Filtration n}
variable {S : Mat m} {T : Mat n}

/-! ## Conjugate flag in frame coordinates -/

private lemma orthogonal (s : PolarizedFlagFrame P F p S) (w r : ℤ) (v : m → ℂ) :
    (∀ u ∈ F r, P.h u v = 0) ↔
      v ∈ push S (standardFiltration (fun i => w - p i)) (w - r + 1) := by
  obtain ⟨y, rfl⟩ := mat_surj s.isUnit v
  change (∀ u ∈ F r, P.model.h u (S *ᵥ y) = 0) ↔ _
  rw [mulVec_mem_push_iff s.isUnit, mem_standardFiltration]
  constructor
  · intro h i hi
    have ho := h _ (s.mem.mpr (single_mem_standardFiltration i (by omega)))
    rw [s.pairing] at ho
    have ne : (-1 : ℂ)^p i ≠ 0 := by simp [zpow_ne_zero]
    simpa [standardPairingMatrix, mulVec_diagonal, ne] using ho
  · intro h u hu
    obtain ⟨x,rfl⟩ := mat_surj s.isUnit u
    rw [s.pairing]
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases lt_or_ge (p i) r with hi|hi
    · simp [s.mem.mp hu i hi]
    · simp [standardPairingMatrix, mulVec_diagonal, h i (by omega)]

lemma antipodal_iff_conjugateFiltration_eq (s : PolarizedFlagFrame P F p S) {w : ℤ} :
    Antipodal P w F ↔ push S (standardFiltration (fun i => w - p i)) = fun r => conjSub (F r) := by
  constructor
  · intro h
    ext r v
    rw [mem_conjSub, show r = w - (w - r + 1) + 1 by omega, h.2, orthogonal s w]
  · intro h
    refine ⟨s.positive, fun r v => ?_⟩
    rw [orthogonal s w, h, mem_conjSub]

/-! ## Frames tensor, as do metric and Antipodal -/

lemma tensorFiltration_standard (p : m → ℤ) (q : n → ℤ) :
    tensorFiltration (standardFiltration p) (standardFiltration q) = standardFiltration (fun i => p i.1 + q i.2) := by
  funext r
  apply le_antisymm
  · refine convSub_le fun a b e => Submodule.map₂_le.mpr fun x hx y hy i hi => ?_
    change x i.1 * y i.2 = 0
    change p i.1 + q i.2 < r at hi
    by_cases h : p i.1 < a
    · rw [hx _ h, zero_mul]
    · rw [hy _ (by omega), mul_zero]
  · intro v hv
    rw [← one_mulVec v, mulVec_sum_col]
    apply Submodule.sum_mem
    rintro ⟨i,j⟩ _
    by_cases h : p i + q j < r
    · rw [hv _ h, zero_smul]
      apply Submodule.zero_mem
    apply Submodule.smul_mem
    have t := apply_mem_convSub vecTensor (single_mem_standardFiltration (p := p) i le_rfl)
      (single_mem_standardFiltration (p := q) (r := r - p i) j (by omega))
    rw [vecTensor_single_single, one_mul, add_sub_cancel] at t
    convert t
    ext k
    simp [Matrix.col, Matrix.one_apply, Pi.single_apply]


lemma PolarizedFlagFrame.tensor (s : PolarizedFlagFrame P F p S) (t : PolarizedFlagFrame Q G q T) :
    PolarizedFlagFrame (tensorPairing P Q) (tensorFiltration F G) (fun i => p i.1 + q i.2) (S ⊗ₖ T) where
  isUnit := Matrix.IsUnit.kronecker s.isUnit t.isUnit
  step i := by
    have hp : -(P.L : ℤ) ≤ p i.1 ∧ p i.1 ≤ P.L := Finset.mem_Icc.mp (s.step _)
    have hq : -(Q.L : ℤ) ≤ q i.2 ∧ q i.2 ≤ Q.L := Finset.mem_Icc.mp (t.step _)
    apply Finset.mem_Icc.mpr
    change -((P.L + Q.L : ℕ) : ℤ) ≤ p i.1 + q i.2 ∧ _ ≤ ((P.L + Q.L : ℕ) : ℤ)
    omega
  push := by rw [← tensorFiltration_standard, push_tensorFiltration, s.push, t.push]
  diag := by
    dsimp only [tensorPairing]
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, s.diag, t.diag]
    simp [standardPairingMatrix, diagonal_kronecker_diagonal, zpow_add₀]

lemma tensorPairing_positive (h : P.Positive F) (k : Q.Positive G) :
    (tensorPairing P Q).Positive (tensorFiltration F G) := by
  obtain ⟨_,_,s⟩ := PolarizedFlagFrame.of_positive h
  obtain ⟨_,_,t⟩ := PolarizedFlagFrame.of_positive k
  exact (PolarizedFlagFrame.tensor s t).positive


lemma tensorPairing_antipodal {w w' : ℤ} (h : Antipodal P w F) (k : Antipodal Q w' G) :
    Antipodal (tensorPairing P Q) (w+w') (tensorFiltration F G) := by
  obtain ⟨p,S,s⟩ := PolarizedFlagFrame.of_positive h.1
  obtain ⟨q,T,t⟩ := PolarizedFlagFrame.of_positive k.1
  rw [antipodal_iff_conjugateFiltration_eq (s.tensor t)]
  simp only [add_sub_add_comm]
  rw [← tensorFiltration_standard (fun i => w - p i) (fun i => w' - q i),
      push_tensorFiltration, (antipodal_iff_conjugateFiltration_eq s).mp h, (antipodal_iff_conjugateFiltration_eq t).mp k]
  exact funext fun i => (conjSub_convSub i).symm

lemma tensorPairing_metric (h : P.Positive F) (k : Q.Positive G) :
    (tensorPairing P Q).H (tensorFiltration F G) = P.H F ⊗ₖ Q.H G := by
  obtain ⟨p,S,s⟩ := PolarizedFlagFrame.of_positive h
  obtain ⟨q,T,t⟩ := PolarizedFlagFrame.of_positive k
  have f := PolarizedFlagFrame.tensor s t
  have u : IsUnit (S ⊗ₖ T)ᴴ := f.isUnit.star
  apply u.mul_left_cancel
  apply f.isUnit.mul_right_cancel
  rw [f.metric, conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul,
      s.metric, t.metric, one_kronecker_one]


lemma tensorPairing_metric_vecTensor (h : P.Positive F) (k : Q.Positive G)
    (x : m → ℂ) (y : n → ℂ) :
    star (vecTensor x y) ⬝ᵥ (tensorPairing P Q).H (tensorFiltration F G) *ᵥ vecTensor x y =
      (star x ⬝ᵥ P.H F *ᵥ x) * (star y ⬝ᵥ Q.H G *ᵥ y) := by
  have e : star (vecTensor x y) = vecTensor (star x) (star y) :=
    funext (fun i => map_mul (starRingEnd ℂ) (x i.1) (y i.2))
  rw [tensorPairing_metric h k, e, kronecker_mulVec_vecTensor, dotProduct_vecTensor_vecTensor]

/-! ## Prescribing indices -/

variable {p' : m → ℤ} {A : Mat m}

/-- Existence of a permutation increasing degrees. -/
private lemma perm_le (hs : IsUnit S) (ha : IsUnit A)
    (h : push A (standardFiltration p) = push S (standardFiltration p')) :
    ∃ σ : Equiv.Perm m, ∀ i, p i ≤ p' (σ i) := by
  obtain ⟨σ,hσ⟩ := perm_ne_zero ((mat_inv_unit hs).mul ha)
  refine ⟨σ, fun i => not_lt.mp fun hi => hσ i ?_⟩
  have m : (S⁻¹ * A) *ᵥ Pi.single i 1 ∈ standardFiltration p' (p i) := by
    rw [← mulVec_mem_push_iff hs, mulVec_mulVec, ← mul_assoc, mat_mul_inv hs, one_mul,
      ← h, mulVec_mem_push_iff ha]
    exact single_mem_standardFiltration i le_rfl
  simpa using m (σ i) hi


lemma exists_equiv_of_push_standardFiltration_eq (ha : IsUnit A) (hs : IsUnit S)
    (h : push A (standardFiltration p) = push S (standardFiltration p')) :
    ∃ σ : Equiv.Perm m, p = p' ∘ σ := by
  obtain ⟨σ,hσ⟩ := perm_le hs ha h
  obtain ⟨τ,hτ⟩ := perm_le ha hs h.symm
  refine ⟨σ, funext fun i => ?_⟩
  by_contra ne
  have l := Finset.sum_lt_sum (fun i _ => hσ i) ⟨i, Finset.mem_univ _, (hσ i).lt_of_ne ne⟩
  rw [Equiv.sum_comp σ, ← Equiv.sum_comp τ p] at l
  exact l.not_ge (Finset.sum_le_sum (fun i _ => hτ i))

lemma PolarizedFlagFrame.reindex (s : PolarizedFlagFrame P F p S) (σ : Equiv.Perm m) :
    PolarizedFlagFrame P F (p ∘ σ) (S.submatrix id σ) := by
  have dg : (S.submatrix id σ)ᴴ * P.Q * S.submatrix id σ = standardPairingMatrix (p ∘ σ) := by
    change (Sᴴ * P.Q * S).submatrix σ σ = _
    rw [s.diag, standardPairingMatrix, submatrix_diagonal_equiv]
    rfl
  have u : IsUnit (standardPairingMatrix (p ∘ σ)) := (standardPairing _).isUnit
  rw [← dg] at u
  have hu : IsUnit (S.submatrix id σ) :=
    isUnit_of_mul_isUnit_right u
  refine ⟨hu, fun i => s.step _, PolarizedFlagFrame.push_grade s.positive ?_ hu, dg⟩
  intro i
  have h := s.grade (σ i)
  rw [mulVec_single_one] at h ⊢
  exact h


/-- One can prescribe frame labels compatible with the filtration. -/
lemma exists_polarizedFlagFrame_of_push (hf : P.Positive F) (ha : IsUnit A)
    (h : push A (standardFiltration p) = F) :
    ∃ S, PolarizedFlagFrame P F p S := by
  obtain ⟨p',S,s⟩ := PolarizedFlagFrame.of_positive hf
  obtain ⟨σ,rfl⟩ := exists_equiv_of_push_standardFiltration_eq ha s.isUnit (h.trans s.push.symm)
  exact ⟨_,PolarizedFlagFrame.reindex s σ⟩


lemma nonpos_of_push_standardFiltration_one_eq_bot (ha : IsUnit A) (h : push A (standardFiltration p) 1 = ⊥) (i) :
    p i ≤ 0 := by
  by_contra! hi
  have e := (mulVec_mem_push_iff ha).mpr
    (single_mem_standardFiltration (p := p) (r := 1) i (by omega))
  rw [h, Submodule.mem_bot, ← mulVec_zero A] at e
  simpa using congrFun (mulVec_injective_iff_isUnit.mpr ha e) i

lemma PolarizedFlagFrame.degree_bounds {w : ℤ} (s : PolarizedFlagFrame P F p S) (a : Antipodal P w F)
    (z : F 1 = ⊥) (i) : w ≤ p i ∧ p i ≤ 0 := by
  refine ⟨?_, nonpos_of_push_standardFiltration_one_eq_bot s.isUnit (by rw [s.push, z]) i⟩
  exact sub_nonpos.mp (nonpos_of_push_standardFiltration_one_eq_bot (p := fun i => w - p i) s.isUnit
    (by simp [(antipodal_iff_conjugateFiltration_eq s).mp a, z]) i)

end OAI.NumberTheory.Transcendence.IteratedPeriods
