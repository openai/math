module

public import OAI.NumberTheory.Transcendence.MixedTate.TMatrix.Sys
import OAI.NumberTheory.Transcendence.Groups.Hodge.Exhaust

/-!
# Reading off the filtrations in triangular systems
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.TMatrix

open Groups Matrix

variable {n : Type} [DecidableEq n] [Fintype n] (p : TMatrix n)

lemma compare_T (t : HT) (x : n → ℂ) (i : n) :
    (p.P.val *ᵥ ((p.toSys.T t).val *ᵥ x)) i =
      hodgeChar (-p.deg i, -p.deg i) t * (p.P.val *ᵥ x) i := by
  rw [mulVec_mulVec, ← Units.val_mul, toSys_T, ← mul_assoc,
    mul_inv_cancel_left, Units.val_mul, ← mulVec_mulVec, gradeUnit_val,
    mulVec_diagonal]
  simp [hodgeChar_apply, mul_zpow, mul_comm]

lemma mem_hodgePiece_iff (x : n → ℂ) (i : ℤ × ℤ) :
    x ∈ p.toSys.hodgePiece id i ↔
      ∀ j, (-p.deg j, -p.deg j) ≠ i → (p.P.val *ᵥ x) j = 0 := by
  rw [RSys.mem_hodgePiece]
  simp only [id_eq]
  constructor
  · intro h j hj
    by_contra hne
    apply hj
    apply hodgeChar_injective
    ext t
    apply mul_right_cancel₀ hne
    rw [← compare_T, h t, mulVec_smul]
    rfl
  · intro h t
    apply (mulVec_injective_iff_isUnit.mpr (Units.isUnit p.P))
    ext j
    rw [compare_T, mulVec_smul, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_ne (-p.deg j, -p.deg j) i with he|he
    · rw [he]
    · rw [h j he, mul_zero, mul_zero]

lemma mem_pieces_iff (x : n → ℂ) (test : ℤ × ℤ → Prop) :
    x ∈ ⨆ i, ⨆ _ : test i, p.toSys.hodgePiece id i ↔
      ∀ j, ¬test (-p.deg j, -p.deg j) → (p.P.val *ᵥ x) j = 0 := by
  constructor
  · intro hx j hj
    rw [iSup_subtype'] at hx
    refine Submodule.iSup_induction _ (motive := fun y => (p.P.val *ᵥ y) j = 0) hx
      (fun i y hy => ?_) (by simp) (fun y z hy hz => by simp [mulVec_add, hy, hz])
    exact (mem_hodgePiece_iff ..).mp hy j (fun he => hj (he.symm ▸ i.property))
  · intro h
    rw [← one_mulVec x, ← p.P.inv_mul, ← mulVec_mulVec,
      ← Finset.univ_sum_single (p.P.val *ᵥ x), mulVec_sum]
    apply Submodule.sum_mem
    intro j _
    by_cases hj : test (-p.deg j, -p.deg j)
    · apply Submodule.mem_iSup_of_mem (-p.deg j, -p.deg j)
      apply Submodule.mem_iSup_of_mem hj
      rw [mem_hodgePiece_iff]
      intro l hl
      rw [mulVec_mulVec, Units.mul_inv, one_mulVec, Pi.single_eq_of_ne (show l ≠ j by
        rintro rfl; exact hl rfl)]
    · rw [h j hj, Pi.single_zero, mulVec_zero]
      exact Submodule.zero_mem _

lemma mem_F_iff (x : n → ℂ) (r : ℤ) :
    x ∈ p.toSys.F id r ↔ ∀ j, -p.deg j < r → (p.P.val *ᵥ x) j = 0 := by
  simpa only [RSys.F, not_le] using mem_pieces_iff p x (fun i => r ≤ i.1)

lemma mem_W_iff_dR (x : n → ℂ) (w : ℤ) :
    x ∈ p.toSys.W id w ↔ ∀ j, w < -2 * p.deg j → (p.P.val *ᵥ x) j = 0 := by
  simpa only [RSys.W, not_le, neg_mul, two_mul, neg_add_rev] using
    mem_pieces_iff p x (fun i => i.1 + i.2 ≤ w)

lemma mem_FdR_iff (y : n → ℂ) (r : ℤ) :
    y ∈ p.toSys.FdR id r ↔ ∀ j, -p.deg j < r → y j = 0 := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (mem_F_iff ..).mp hx
  · intro h
    have he : p.P.val *ᵥ ((p.P⁻¹).val *ᵥ y) = y := by simp
    refine ⟨_, ?_, he⟩
    apply (mem_F_iff ..).mpr; rwa [he]

lemma mem_W_iff (x : n → ℂ) (w : ℤ) :
    x ∈ p.toSys.W id w ↔ ∀ j, w < -2 * p.deg j → x j = 0 := by
  have step {c : ℂ} {A : Matrix n n ℂ} (hA : TriDeg p.deg c A)
      {v : n → ℂ} (hv : ∀ j, w < -2 * p.deg j → v j = 0) :
      ∀ j, w < -2 * p.deg j → (A *ᵥ v) j = 0 := by
    intro j hj
    apply Finset.sum_eq_zero
    intro i _
    change A j i * v i = 0
    rcases lt_or_ge (p.deg j) (p.deg i) with h|h
    · rw [hA j i h.le, ite_eq_right (ne_of_apply_ne _ h.ne), zero_mul]
    · rw [hv i (by omega), mul_zero]
  rw [mem_W_iff_dR]
  exact ⟨fun hy => by simpa using step p.triangular_inv hy, step p.triangular⟩

end OAI.NumberTheory.Transcendence.MixedTate.TMatrix
