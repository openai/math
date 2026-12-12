module

public import OAI.NumberTheory.Transcendence.Curves.GM.Basic
public import OAI.NumberTheory.Transcendence.MixedTate.TMatrix.Reindex

/-!
# The Kummer matrix is a path matrix

In length one on Gm with dlog and a path giving the desired logarithm.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.GM

open Complex Matrix MixedTate

def letter : Word Unit 1 := ⟨[()], le_rfl⟩
def empty : Word Unit 1 := ⟨[], Nat.zero_le _⟩

@[simp] theorem val_letter : letter.val = [()] := rfl
@[simp] theorem val_empty : empty.val = [] := rfl

@[elab_as_elim] theorem casesWord {motive : Word Unit 1 → Prop}
    (h : motive letter) (g : motive empty) (w : Word Unit 1) : motive w := by
  rcases w with ⟨_ | ⟨⟨⟩, _ | _⟩, hw⟩
  · exact g
  · exact h
  · simp at hw

theorem extSeries {A : Type*} [Zero A] {x y : TWords A Unit 1}
    (h : x letter = y letter) (g : x empty = y empty) : x = y := by
  apply Series.coeff_injective
  funext i
  rw [Series.coeff_eq, Series.coeff_eq]
  cases i using casesWord
  · exact h
  · exact g

def wordEquiv : Fin 2 ≃ Word Unit 1 where
  toFun := ![letter, empty]
  invFun w := if w = letter then 0 else 1
  left_inv i := by fin_cases i <;> simp [show empty ≠ letter by decide]
  right_inv w := by cases w using casesWord <;> simp [show empty ≠ letter by decide]

@[simp] theorem wordEquiv_zero : wordEquiv 0 = letter := rfl
@[simp] theorem wordEquiv_one : wordEquiv 1 = empty := rfl
@[simp] theorem wordEquiv_symm_letter : wordEquiv.symm letter = 0 := wordEquiv.symm_apply_apply 0
@[simp] theorem wordEquiv_symm_empty : wordEquiv.symm empty = 1 := wordEquiv.symm_apply_apply 1

variable (ℓ : ℂ)

def matrix : TMatrix (Word Unit 1) :=
  (TMatrix.step 0 ℓ).reindex wordEquiv

theorem matrix_apply (i j) :
    (matrix ℓ).P i j =
      !![tatePeriod, ℓ; 0, 1] (wordEquiv.symm i) (wordEquiv.symm j) := by
  simp [matrix, TMatrix.reindex_apply, TMatrix.step_P]

theorem matrix_toSys : (matrix ℓ).toSys = (kummer ℓ).reindex wordEquiv :=
  TMatrix.reindex_toSys ..

theorem matrix_deg (i) : (matrix ℓ).deg i = (i.val.length : ℤ) := by
  cases i using casesWord <;> simp [matrix, TMatrix.step_deg]

variable {k : Type} [Field k] {ι : k →+* ℂ} {x y : Sol ι (R k)}

local notation "p" => puncture k

private theorem hol_eq
    (γ : πpath (poleEquiv p ι x) (poleEquiv p ι y)) (n : ℤ)
    (hn : iteratedIntegral γ [poleForm (poleMap p ι) ()] = ℓ + n * tatePeriod) :
    poleHolonomy (poleMap p ι) (.fin 1) γ =
      (n : ℚ) • wordColumn (matrix ℓ) letter + wordColumn (matrix ℓ) empty := by
  apply extSeries <;>
    rw [Series.add_apply, Series.smul_apply, wordColumn_coeff, wordColumn_coeff,
      poleHolonomy, holonomy_apply _ _ (BWord.allows_length _)] <;>
    simp [hn, matrix_apply, add_comm, Rat.smul_def]

theorem isPathMatrix (h : exp ℓ = y (t k) / x (t k)) :
    IsPathMatrix (poleMap p ι) (poleEquiv p ι x) (poleEquiv p ι y) 1 (matrix ℓ) := by
  refine ⟨matrix_deg ℓ, le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)⟩
  · let V := ordinaryRat (poleMap p ι) (poleEquiv p ι x) (poleEquiv p ι y) 1
    have hmem (n : ℤ) :
        (n : ℚ) • wordColumn (matrix ℓ) letter + wordColumn (matrix ℓ) empty ∈ V := by
      have hn : exp (ℓ + n * tatePeriod) = y (t k) / x (t k) := by
        rw [← h, exp_add, exp_int_mul, exp_tatePeriod, _root_.one_zpow, mul_one]
      rw [← hol_eq _ _ _ (single_expPath _ hn)]
      exact poleHolonomy_mem _ _ _
    have he : wordColumn (matrix ℓ) empty ∈ V := by simpa using hmem 0
    rintro _ ⟨w,rfl⟩
    cases w using casesWord
    · simpa using V.sub_mem (hmem 1) he
    · exact he
  · rintro _ ⟨γ,rfl⟩
    have he : exp (iteratedIntegral γ [poleForm (poleMap p ι) ()]) = exp ℓ := by
      simp [exp_single_pole, h, poleEquiv_apply]
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.mp he
    dsimp only [SetLike.mem_coe]
    rw [hol_eq _ _ _ hn]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩))
      (Submodule.subset_span ⟨_,rfl⟩)

end OAI.NumberTheory.Transcendence.Curves.GM
