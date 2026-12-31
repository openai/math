module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Sprayer.SprayBounds
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Sheet.CastWet

/-!
# Presetting the spray

The pattern used to build the physical gate is independent of the specialization.
The true, specialized pattern matches the period lattice shear.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates.Sprayer


open Matrix Real
open scoped Matrix.Norms.Operator

variable {ρ ι : Type} (S : Sprayer ρ ι)

/-- Swatch restricted to potentially active entries, strictly off-diagonal.
Use the same rule also with the true archimedean pattern at a given site. -/
def stencil (B : Matrix ρ ρ ℚ) (F : Sheet.Swatch ρ ι) :
    S.Pattern where
  F i j := if S.level j < S.level i ∧ B i j ≠ 0 then F i j else 0
  lower := by
    intro i j hn
    split at hn
    · exact (by assumption : S.level j < S.level i ∧ B i j ≠ 0).1
    · exact (hn rfl).elim

variable (B : Matrix ρ ρ ℚ) (F : Sheet.Swatch ρ ι)

lemma stencil_active {i j} (ha : (S.stencil B F).F i j ≠ 0) :
    i ≠ j ∧ B i j ≠ 0 := by
  simp only [stencil] at ha
  split at ha
  · rename_i he
    exact ⟨fun h => he.1.ne (congrArg _ h.symm), he.2⟩
  · exact (ha rfl).elim

variable [Fintype ι] [DecidableEq ι] {p : Nat.Primes} (v : ρ → Sheet p ι)

/-- True pattern of the rational brush on the sheets. -/
def actual : S.Pattern :=
  S.stencil B fun i j => (v j).arch (v i) (B i j)

lemma actual_lin [Fintype ρ] (h : CastFlow S.level B) (x : ρ → ι → ℝ) (i : ρ) :
    (S.actual B v).lin x i = ∑ j, (v j).arch (v i) (B i j) *ᵥ x j := by
  classical
  rw [Pattern.lin_apply, Pattern.shift,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [h.diag, Sheet.arch_one, actual, stencil, lt_self_iff_false, false_and, ↓reduceIte,
    zero_mulVec, zero_add, one_mulVec]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  by_cases e : B i j = 0
  · simp [e, Sheet.arch_zero]
  · rw [ite_eq_left ⟨h.step (Finset.mem_erase.mp hj).1.symm e, e⟩]

lemma actual_lattice [Fintype ρ] (h : Sheet.Wet v S.level B)
    (x : ∀ i, (v i).mark.J) :
    (S.actual B v).lin (fun j => (x j).val.1) = fun i => (h.lattice x i).val.1 :=
  funext fun i => (S.actual_lin _ _ h.toCastFlow _ i).trans (h.lattice_val x i).symm

variable {S B F v}

lemma stencil_size (h : Sheet.Ready v S.s B F) (i j) :
    ‖(S.stencil B F).F i j‖ ≤ pot S.s 0.010 := by
  simp only [stencil]
  split
  · rename_i he
    exact h.size (fun hij => he.1.ne (congrArg _ hij.symm)) he.2
  rw [norm_zero]
  exact (exp_pos _).le

lemma stencil_near (h : Sheet.Ready v S.s B F) (i j) :
    ‖(S.actual B v).F i j - (S.stencil B F).F i j‖ ≤ exp (-100*S.s) := by
  simp only [actual, stencil]
  split
  · rename_i he
    exact h.near (fun hij => he.1.ne (congrArg _ hij.symm)) he.2
  rw [sub_self, norm_zero]
  positivity

lemma actual_size (h : Sheet.Ready v S.s B F) (i j) :
    ‖(S.actual B v).F i j‖ ≤ exp (-100*S.s) + pot S.s 0.010 :=
  (norm_le_norm_sub_add _ _).trans (add_le_add (stencil_near h i j) (stencil_size h i j))

end OAI.NumberTheory.Langlands.LatticeModifications.Rates.Sprayer
