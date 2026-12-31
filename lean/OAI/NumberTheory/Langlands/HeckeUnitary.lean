module

public import OAI.NumberTheory.Langlands.HeckeDefs
public import Mathlib.Topology.Algebra.PontryaginDual

/-!
# Unitary characters
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.Langlands

section Monoid

variable {G H : Type*} [Monoid G] [Monoid H] [TopologicalSpace G] [TopologicalSpace H]

namespace OAI.NumberTheory.Langlands.ContinuousMonoidHom.IsUnitary
open _root_.ContinuousMonoidHom

variable {χ η : G →ₜ* ℂˣ}

@[simp]
theorem one : (1 : G →ₜ* ℂˣ).IsUnitary := by
  intro g
  simp

theorem mul (hχ : χ.IsUnitary) (hη : η.IsUnitary) : (χ * η).IsUnitary := by
  intro g
  simp [hχ g, hη g]

theorem inv (hχ : χ.IsUnitary) : χ⁻¹.IsUnitary := by
  intro g
  change ‖(↑((χ g)⁻¹) : ℂ)‖ = 1
  simp [hχ g]

theorem div (hχ : χ.IsUnitary) (hη : η.IsUnitary) : (χ / η).IsUnitary :=
  div_eq_mul_inv χ η ▸ hχ.mul hη.inv

theorem pow (hχ : χ.IsUnitary) (n : ℕ) : (χ ^ n).IsUnitary := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul hχ

theorem zpow (hχ : χ.IsUnitary) (n : ℤ) : (χ ^ n).IsUnitary := by
  cases n with
  | ofNat n => exact hχ.pow n
  | negSucc n => exact (hχ.pow (n+1)).inv

theorem comp (hχ : χ.IsUnitary) (f : H →ₜ* G) : (χ.comp f).IsUnitary :=
  fun x ↦ hχ (f x)

theorem inv_eq_conj (hχ : χ.IsUnitary) (g : G) :
    (χ⁻¹ g : ℂ) = (starRingEnd ℂ) (χ g) :=
  (Units.val_inv_eq_inv_val _).trans (Complex.inv_eq_conj (hχ g))

set_option backward.isDefEq.respectTransparency.types false in
/-- Regard a unitary character as a character taking values in the circle. -/
def toDual (hχ : χ.IsUnitary) : PontryaginDual G where
  toFun g := ⟨χ g, (dist_zero_right _).trans (hχ g)⟩
  map_one' := by ext; simp
  map_mul' := by intros; ext; simp
  continuous_toFun := (Units.continuous_val.comp χ.continuous).subtype_mk _

@[simp] theorem coe_toDual_apply (hχ : χ.IsUnitary) (g : G) :
    (hχ.toDual g : ℂ) = χ g := rfl

end OAI.NumberTheory.Langlands.ContinuousMonoidHom.IsUnitary

namespace OAI.NumberTheory.Langlands.PontryaginDual
open scoped _root_.PontryaginDual

/-- Regard a character taking values in the circle as a character taking values in ℂˣ. -/
def toUnits (χ : PontryaginDual G) : G →ₜ* ℂˣ where
  toFun g := Circle.toUnits (χ g)
  map_one' := by simp
  map_mul' := by intros; simp
  continuous_toFun := Units.isEmbedding_val₀.continuous_iff.mpr
    (continuous_subtype_val.comp (map_continuous χ))

@[simp] theorem coe_toUnits_apply (χ : PontryaginDual G) (g : G) :
    (χ.toUnits g : ℂ) = χ g := rfl

theorem isUnitary_toUnits (χ : PontryaginDual G) : χ.toUnits.IsUnitary :=
  fun g ↦ Circle.norm_coe (χ g)

@[simp] theorem toUnits_toDual (χ : PontryaginDual G) :
    χ.isUnitary_toUnits.toDual = χ := rfl

@[simp] theorem toDual_toUnits {χ : G →ₜ* ℂˣ} (hχ : χ.IsUnitary) :
    hχ.toDual.toUnits = χ := ContinuousMonoidHom.ext (fun _ ↦ Units.ext rfl)

@[simp] theorem toUnits_one : (1 : PontryaginDual G).toUnits = 1 :=
  ContinuousMonoidHom.ext (fun _ ↦ Units.ext rfl)

@[simp] theorem toUnits_mul (χ η : PontryaginDual G) :
    (χ * η).toUnits = χ.toUnits * η.toUnits :=
  ContinuousMonoidHom.ext (fun _ ↦ Units.ext rfl)

end OAI.NumberTheory.Langlands.PontryaginDual

end Monoid

variable {G : Type*} [Group G] [TopologicalSpace G]

theorem OAI.NumberTheory.Langlands.isUnitary_of_compact [CompactSpace G] (χ : G →ₜ* ℂˣ) : χ.IsUnitary := by
  have hc : Continuous (fun x ↦ ‖(χ x : ℂ)‖) := (Units.continuous_val.comp χ.continuous).norm
  obtain ⟨z, -, hz⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
  have upper (x : G) : ‖(χ x : ℂ)‖ ≤ 1 := by
    apply le_of_mul_le_mul_right ?_ (norm_pos_iff.mpr (χ z).ne_zero)
    simpa using hz (Set.mem_univ (x * z))
  intro x
  refine le_antisymm (upper x) ?_
  have hi := upper x⁻¹
  rw [map_inv, Units.val_inv_eq_inv_val, norm_inv] at hi
  exact (inv_le_one₀ (norm_pos_iff.mpr (χ x).ne_zero)).mp hi

/-- The multiplicative group of ℂ has no small subgroups (power test). -/
theorem OAI.NumberTheory.Langlands.eq_one_of_small_powers {z : ℂ} (h : ∀ n : ℕ, ‖z ^ n - 1‖ ≤ 1/2) : z = 1 := by
  let r (n : ℕ) := ‖z ^ n - 1‖
  have hb : BddAbove (Set.range r) := ⟨1/2, Set.forall_mem_range.mpr h⟩
  let M := ⨆ n, r n
  have hM : M ≤ M * 2 / 3 := by
    apply ciSup_le
    intro n
    have h₂ : (3 : ℝ) / 2 ≤ ‖z ^ n + 1‖ := by
      have h' := norm_sub_le (z ^ n + 1) (z ^ n - 1)
      rw [show z ^ n + 1 - (z ^ n - 1) = 2 from by ring, Complex.norm_ofNat] at h'
      linarith [h n]
    have : r n * (3 / 2) ≤ M := calc
      _ ≤ r n * ‖z ^ n + 1‖ := mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)
      _ = r (n * 2) := by
        unfold r
        rw [← norm_mul, pow_mul]
        congr 1
        ring
      _ ≤ M := le_ciSup hb _
    linarith
  have h1 : r 1 ≤ 0 := (le_ciSup hb 1).trans (show M ≤ 0 by linarith)
  simpa [r, sub_eq_zero] using h1
