module

public import OAI.NumberTheory.ShaFiniteness.Arch.Test
public import OAI.NumberTheory.ShaFiniteness.Op.Rat

/-!
# Controlled gate operators
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits NSA Pas Classical

namespace OAI.NumberTheory.ShaFiniteness.Op

variable {S : Obj.{0}} [HIdx S] {K G : Type} [Field K] [Group G]
variable (g : S ⟶ᵢ fixed G)

lemma coeff_control (i j : S) (h : Hy G) :
    (control g : Op S K G).coeff i j h = if i = j ∧ g i = h then 1 else 0 := by
  split_ifs with e <;> standardize with e
  · rcases e with ⟨rfl, rfl⟩; simp
  · rw [Matrix.diagonal_apply]
    split <;> simp_all

lemma binary_control : (control g : Op S K G).Binary := by
  intro i j h
  rw [coeff_control]
  split <;> simp

lemma cost_control [NumberField K] (n : ℕˢ) :
    (control g : Op S K G).cost n = 0 := (binary_control g).cost _

lemma supported_control_iff {s : Set G} :
    (control g : Op S K G).Supported s ↔ ★(∀ i, g i ∈ s) := by
  standardize
  constructor
  · exact fun h i => h i i _ (by simp)
  · intro h i j a e
    rw [Matrix.diagonal_apply] at e
    split at e <;> simp [Finsupp.single_apply] at e
    subst a; exact h _

lemma coeff_control_mul (B : Op S K G) (i j : S) (h : Hy G) :
    (control g * B).coeff i j h = B.coeff i j ((g i)⁻¹ * h) := by
  standardize
  rw [Matrix.diagonal_mul, MonoidAlgebra.coeff_single_mul_apply, one_mul]

lemma coeff_mul_control (B : Op S K G) (i j : S) (h : Hy G) :
    (B * control g).coeff i j h = B.coeff i j (h * (g j)⁻¹) := by
  standardize
  rw [Matrix.mul_diagonal, MonoidAlgebra.coeff_mul_single_apply, mul_one]

lemma control_mul (g' : S ⟶ᵢ fixed G) :
    control g * control g' = (control ★(fun i => g i * g' i) : Op S K G) := by
  standardize
  simp [Matrix.diagonal_mul_diagonal, MonoidAlgebra.single_mul_single]

lemma control_const (g : G) :
    (control ★(fun _ => g) : Op S K G) = (gate g : Op S K G) := by
  standardize; rfl

lemma control_mask_commute (p : IPred S) :
    Commute (control g) (mask p : Op S K G) := by
  apply Op.ext
  intro i j h
  rw [coeff_mask_mul, coeff_mul_mask, coeff_control]
  by_cases e : i = j
  · subst j; rfl
  simp [e]

lemma inflate_control {T : Obj.{0}} [HIdx T] (x : HP T S) :
    inflate x (control g) = (control (icomp g (hpGet x)) : Op T K G) := by
  standardize
  exact x.vary_diagonal _

lemma control_mul_inv :
    control g * (control ★(fun i => (g i)⁻¹) : Op S K G) = (1 : Op S K G) := by
  rw [control_mul, ← gate_one, ← control_const]
  congr 1
  standardize; simp

lemma control_inv_mul :
    (control ★(fun i => (g i)⁻¹) : Op S K G) * control g = (1 : Op S K G) := by
  rw [control_mul, ← gate_one, ← control_const]
  congr 1
  standardize; simp

lemma unit_control : IsUnit (control g : Op S K G) :=
  isUnit_iff_exists.mpr ⟨_, control_mul_inv _, control_inv_mul _⟩

lemma inverse_control : Ring.inverse (control g : Op S K G) =
    (control ★(fun i => (g i)⁻¹) : Op S K G) :=
  Ring.inverse_unit (⟨control g, _, control_mul_inv _, control_inv_mul _⟩ : (Op S K G)ˣ)

end OAI.NumberTheory.ShaFiniteness.Op
