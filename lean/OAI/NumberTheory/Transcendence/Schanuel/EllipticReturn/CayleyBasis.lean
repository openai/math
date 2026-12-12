module

public import OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Tile
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Cayley basis for the deck action

A Gaussian change of basis conjugates the contragredient representation.
The level two congruence preserves integrality of the resulting matrices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn

open Matrix
open scoped MatrixGroups

local notation "G" => Matrix (Fin 2) (Fin 2) GaussianInt

def gI : GaussianInt := ⟨0, 1⟩

@[simp] theorem coe_gI : (gI : ℂ) = Complex.I := by
  simp [gI, GaussianInt.toComplex_def']

def basis : G := !![-gI, 1; gI, 1]
def basis' : G := !![gI, -gI; 1, 1]

theorem basis_mul : basis * basis' = 1 + 1 := by
  ext i j
  all_goals fin_cases i <;> fin_cases j <;>
    simp [basis, basis', gI, Matrix.mul_apply, Fin.sum_univ_two]

theorem basis'_mul : basis' * basis = 1 + 1 := by
  ext i j
  all_goals fin_cases i <;> fin_cases j <;>
    simp [basis, basis', gI, Matrix.mul_apply, Fin.sum_univ_two]

theorem basis_cancel {A B : G} (h : A * basis = B * basis) : A = B := by
  have e := congrArg (· * basis') h
  simp only [mul_assoc, basis_mul, mul_add, mul_one] at e
  ext i j
  · have r := congrArg (fun M => (M i j).re) e
    simp at r
    omega
  · have r := congrArg (fun M => (M i j).im) e
    simp at r
    omega

def contra : SL(2, ℤ) →* G where
  toFun γ := (γ⁻¹).val.transpose.map (Int.castRingHom GaussianInt)
  map_one' := by simp
  map_mul' _ _ := by rw [_root_.mul_inv_rev, SpecialLinearGroup.coe_mul, transpose_mul, Matrix.map_mul]

@[simp] theorem contra_apply (γ) (i j) : contra γ i j = (γ⁻¹).val j i := rfl

private theorem congr_two (g : Deck) : ∃ P : G, contra g.val = 1 + (P + P) := by
  have h := CongruenceSubgroup.Gamma_mem'.mp (g⁻¹).property.1
  have d (i j : Fin 2) :
      2 ∣ (g.val⁻¹).val j i - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp ?_
    push_cast
    rw [sub_eq_zero]
    have e := congrArg (fun b => b.val j i) h
    change (((g.val⁻¹).val j i : ℤ) : ZMod 2) = (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) j i at e
    simpa [Matrix.one_apply, eq_comm] using e
  choose p hp using d
  refine ⟨Matrix.of fun i j => p i j, ?_⟩
  ext i j : 1
  have e : (g.val⁻¹).val j i =
      (1 : Matrix (Fin 2) (Fin 2) ℤ) i j + (p i j + p i j) := by linarith [hp i j]
  simp [e, Matrix.one_apply]

theorem exists_cayley : ∃ f : Deck →* GL (Fin 2) GaussianInt,
    ∀ g, (f g).val * basis = basis * contra g.val := by
  have ex (g : Deck) : ∃ A : G, A * basis = basis * contra g.val := by
    obtain ⟨P, hp⟩ := congr_two g
    exact ⟨1 + basis * P * basis', by simp [hp, mul_add, add_mul, mul_assoc, basis'_mul]⟩
  choose A h using ex
  let f : Deck →* G := {
    toFun := A
    map_one' := basis_cancel (by rw [h]; simp)
    map_mul' g g' := basis_cancel (by
      rw [h, Subgroup.coe_mul, map_mul, mul_assoc, h, ← mul_assoc (A g), h, mul_assoc])
  }
  exact ⟨f.toHomUnits, h⟩

def cayley : Deck →* GL (Fin 2) GaussianInt := exists_cayley.choose

theorem cayley_mul (g : Deck) :
    (cayley g).val * basis = basis * contra g.val :=
  exists_cayley.choose_spec _

theorem cayley_M :
    (cayley M).val = !![1 - gI, gI; -gI, 1 + gI] := by
  apply basis_cancel
  rw [cayley_mul]
  ext i j
  all_goals fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two, M_val, basis, gI]

private theorem mul_bound {A B : G} {a b : ℝ}
    (ha : ∀ i j, ‖(A i j : ℂ)‖ ≤ a) (hb : ∀ i j, ‖(B i j : ℂ)‖ ≤ b)
    (i j : Fin 2) : ‖((A * B) i j : ℂ)‖ ≤ 2 * (a * b) := by
  rw [Matrix.mul_apply, map_sum]
  calc
    _ ≤ ∑ k, ‖((A i k * B k j : GaussianInt) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin 2, a * b := Finset.sum_le_sum fun k _ => by
      rw [map_mul, norm_mul]
      exact mul_le_mul (ha i k) (hb k j) (norm_nonneg _) ((norm_nonneg _).trans (ha i k))
    _ = _ := by simp

theorem norm_cayley_le {g : Deck} {Y : ℝ} (h : TileSize Y g) (i j : Fin 2) :
    ‖((cayley g).val i j : ℂ)‖ ≤ 2 * Real.exp Y := by
  have b : ∀ i j, ‖(basis i j : ℂ)‖ ≤ 1 := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [basis]
  have c : ∀ i j, ‖(contra g.val i j : ℂ)‖ ≤ Real.exp Y := by
    intro i j; simpa using h.inv j i
  have d : ∀ i j, ‖(basis' i j : ℂ)‖ ≤ 1 := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [basis']
  have e := mul_bound (mul_bound b c) d i j
  rw [← cayley_mul, mul_assoc, basis_mul, mul_add, mul_one,
    Matrix.add_apply, map_add, ← two_mul, norm_mul] at e
  norm_num at e
  linarith
