module
public import OAI.NumberTheory.ShaFiniteness.Op.Rat
public import OAI.NumberTheory.RankCircuits.HPerm

/-!
# Spectator permutation operators
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Op
open OAI.NumberTheory.RankCircuits NSA

set_option synthInstance.maxSize 4096

open Classical
variable {S : NSA.Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]

/-- Permutation matrix (pushforward convention). -/
@[internal] def perm (π : HPerm S) : Op S K G :=
  ★ᵢ[S](Matrix.of fun i j => if i = π j then 1 else 0)

theorem coeff_perm_mul (π : HPerm S) (A : Op S K G) (i j : S) (g : Hy G) :
    (perm π * A).coeff i j g = A.coeff (π⁻¹ i) j g := by
  standardize
  simp [Matrix.mul_apply, ← Equiv.symm_apply_eq]

theorem coeff_mul_perm (π : HPerm S) (A : Op S K G) (i j : S) (g : Hy G) :
    (A * perm π).coeff i j g = A.coeff i (π j) g := by
  standardize
  simp [Matrix.mul_apply]

theorem coeff_perm (π : HPerm S) (i j : S) (g : Hy G) :
    (perm π : Op S K G).coeff i j g = if i = π j ∧ 1 = g then 1 else 0 := by
  rw [← one_mul (perm π), coeff_mul_perm, coeff_one]

@[simp]
theorem perm_one : perm 1 = (1 : Op S K G) := by
  exact ext fun i j g => by simp [coeff_perm, coeff_one]

theorem perm_mul (π σ : HPerm S) :
    perm (π * σ) = perm π * (perm σ : Op S K G) := by
  exact ext fun i j g => by simp [coeff_mul_perm, coeff_perm]

@[simp] theorem perm_inv_mul (π : HPerm S) :
    perm π⁻¹ * perm π = (1 : Op S K G) := by rw [← perm_mul]; simp

@[simp] theorem perm_mul_inv (π : HPerm S) :
    perm π * perm π⁻¹ = (1 : Op S K G) := by rw [← perm_mul]; simp

theorem perm_mask (π : HPerm S) (f g : IPred S)
    (h : ∀ i, i ∈ f ↔ π i ∈ g) :
    perm π * mask f = mask g * (perm π : Op S K G) := by
  refine ext fun i j k => ?_
  rw [coeff_mul_mask,coeff_mask_mul,coeff_perm]
  by_cases hij : i = π j
  · rw [hij,h]
  · simp [hij]

@[simp] theorem pure_perm (π : HPerm S) : (perm π : Op S K G).Pure :=
  pure_iff.mpr fun _ _ _ h => by simp [coeff_perm, Ne.symm h]

@[simp] theorem binary_perm (π : HPerm S) : (perm π : Op S K G).Binary :=
  fun _ _ _ => by rw [coeff_perm]; split <;> simp

variable [NumberField K]

@[simp] theorem good_perm (π : HPerm S) (n : ℕˢ) : (perm π : Op S K G).Good n :=
  (binary_perm π).good (pure_perm π).supp

@[simp] theorem rat_perm (π : HPerm S) (n : ℕˢ) : (perm π : Op S K G).Rat n :=
  (good_perm π n).rat

@[simp] theorem cost_perm (π : HPerm S) (n : ℕˢ) : (perm π : Op S K G).cost n = 0 :=
  (binary_perm π).cost n

end OAI.NumberTheory.ShaFiniteness.Op
