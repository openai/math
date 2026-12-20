module
public import OAI.NumberTheory.RankCircuits.Grid.Clears
public import OAI.NumberTheory.RankCircuits.HPerm

/-! Permutation matrices on internal labels. Match Freeze/Render `pm`
  at standard labels. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square.NF
open NSA

variable (k : NF) {I : Obj.{0}}

open Classical in
@[internal] def pm (f : HPerm I) : k.mat I I :=
  ★(Matrix.of fun i j => if i = f j then 1 else 0)

theorem pm_apply (f : HPerm I) (i j : I) [Decidable (i=f j)] :
    k.pm f i j = if i = f j then 1 else 0 := by
  split <;> rename_i h <;> standardize with h <;> simp [h]

theorem ok_pm (f : HPerm I) : OK (k.pm f) := by
  standardize; intro i j; simp only [Matrix.of_apply]; split
  · exact isIntegral_one
  · exact isIntegral_zero

variable [h : HFinite I]

theorem ht_pm (f : HPerm I) : ht (k.pm f) = 0 := by
  standardize with h; classical
  let := Fintype.ofFinite I
  refine le_antisymm (rowHt_le.mpr ⟨le_rfl, ?_⟩) (rowHt_nonneg _)
  intro φ i
  simp only [Matrix.of_apply]
  obtain ⟨j,rfl⟩ := f.surjective i
  simp [apply_ite]

theorem clears_pm (f : HPerm I) : Clears (k.pm f) 1 0 := by
  rw [← k.ht_pm f]; have g := k.ok_pm f
  standardize with g; exact g.clear

theorem price_pm (f : HPerm I) : price (k.pm f) = 0 :=
  le_antisymm (k.clears_pm f).price (by standardize with h; exact rowPrice_nonneg _)

omit h in
theorem pm_one : k.pm (1 : HPerm I) = 1 := by
  standardize; classical
  ext i j
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

variable {k}

theorem mul_pm_apply (A : k.mat I I) (f : HPerm I) (i j : I) :
    (A * k.pm f) i j = A i (f j) := by
  standardize with h; classical
  let := Fintype.ofFinite I
  simp [Matrix.mul_apply]

theorem pm_mul_apply (f : HPerm I) (A : k.mat I I) (i j : I) :
    (k.pm f * A) (f i) j = A i j := by
  standardize with h; classical
  let := Fintype.ofFinite I
  simp [Matrix.mul_apply]

variable (k)

theorem pm_mul (f g : HPerm I) : k.pm (f*g) = k.pm f * k.pm g := by
  standardize with h; classical
  let := Fintype.ofFinite I
  ext i j
  by_cases hij : i = f (g j) <;> simp [Matrix.mul_apply, hij]

theorem full_pm (f : HPerm I) : Full (k.pm f) := by
  have h₁ : k.pm f * k.pm f⁻¹ = 1 := by rw [← pm_mul,mul_inv_cancel,pm_one]
  have h₂ : k.pm f⁻¹ * k.pm f = 1 := by rw [← pm_mul,inv_mul_cancel,pm_one]
  standardize with h h₁ h₂; classical
  let := Fintype.ofFinite I
  rw [Matrix.mulVec_injective_iff_isUnit,isUnit_iff_exists]
  exact ⟨_,h₁,h₂⟩

end OAI.NumberTheory.RankCircuits.Square.NF
