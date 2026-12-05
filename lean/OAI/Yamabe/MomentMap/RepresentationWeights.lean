module

public import OAI.Yamabe.MomentMap.Representation
public import Mathlib.LinearAlgebra.Dimension.Constructions

namespace OAI

@[expose] public section

/-!
# Counting the weights fixed by a diagonal subalgebra

This is an alternative route to nonvanishing of the companion moment.
The count uses only the weights of the matter representation and applies
to any real diagonal subspace.

If `t` is a maximal diagonal stabilizer of a nonzero zero of the moment,
the complexified centralizer tangent and the radial vector should form an
isotropic space of dimension `4 + 2N - dim(t) + 1`. Here `N` counts the
simple factors with identically zero diagonal coordinate on `t`. The weight
count below gives a strictly smaller bound on the possible isotropic dimension.
-/

namespace Yamabe.MomentMap

open Finset
noncomputable section
open Classical

abbrev Diagonal := Fin 4 → ℝ
abbrev DiagonalSpace := Submodule ℝ Diagonal

def bit (i : Fin 2) : ℝ := if i = 0 then 1 else -1

def symWeight (i : Fin 3) : ℝ := ![2, 0, -2] i

/-- Diagonal eigenvalues on the full complex coefficient representation. -/
def diagValue (z : Diagonal) : Weight → ℝ
  | .inl (a, b, c) => bit a * z 0 + bit b * z 1 + bit c * z 2
  | .inr (a, b, d) => bit a * z 0 + symWeight b * z 1 + bit d * z 3

def diagonalLieCoordinates (z : Diagonal) : LieCoordinates
  | .inl (k, h) => if h = 0 then ↑(z k.castSucc) else 0
  | .inr _ => ↑(z 3)

theorem act_diagonal (z : Diagonal) (v : CoefficientSpace) (w : Weight) :
    act (diagonalLieCoordinates z) v w = (diagValue z w : ℂ) * v w := by
  rcases w with ⟨a,b,c⟩ | ⟨a,b,c⟩ <;> fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [act, doublet, triplet, diagonalCoefficient, raise, lower, circle, sign, diagonalLieCoordinates,
      diagValue, bit, symWeight] <;> ring

def zeroWeight (t : DiagonalSpace) (w : Weight) : Prop := ∀ z ∈ t, diagValue z w = 0

def axisZero (t : DiagonalSpace) (k : Fin 4) : Prop := ∀ z ∈ t, z k = 0

def fixedWeights (t : DiagonalSpace) : Finset Weight := univ.filter (zeroWeight t)

def freeFactors (t : DiagonalSpace) : Finset (Fin 3) :=
  univ.filter (fun k => axisZero t k.castSucc)

variable (t : DiagonalSpace)

/-- One weight from each quaternionic pair, grouped by the C or D sign. -/
def tri (c : Fin 2) : Finset (Fin 2) :=
  univ.filter (fun b => zeroWeight t (.inl (0, b, c)))

def charged (d : Fin 2) : Finset (Fin 3) :=
  univ.filter (fun b => zeroWeight t (.inr (0, b, d)))

theorem tri_eq {c b} (h : b ∈ tri t c) {z} (hz : z ∈ t) :
    z 0 + bit b * z 1 + bit c * z 2 = 0 := by
  simpa [diagValue, bit] using (mem_filter.mp h).2 z hz

theorem charged_eq {d b} (h : b ∈ charged t d) {z} (hz : z ∈ t) :
    z 0 + symWeight b * z 1 + bit d * z 3 = 0 := by
  simpa [diagValue, bit] using (mem_filter.mp h).2 z hz

theorem both_tri (hp : (tri t 0).Nonempty) (hn : (tri t 1).Nonempty) :
    (axisZero t 0 ∨ axisZero t 2) ∧ (axisZero t 1 → axisZero t 2) := by
  obtain ⟨i, hi⟩ := hp
  obtain ⟨j, hj⟩ := hn
  have hp z (hz : z ∈ t) := tri_eq t hi hz
  have hn z (hz : z ∈ t) := tri_eq t hj hz
  constructor
  · by_cases h : i = j
    · subst j
      right
      intro z hz
      have h₁ := hp z hz
      have h₂ := hn z hz
      simp [bit] at h₁ h₂
      linarith
    · left
      intro z hz
      have h₁ := hp z hz
      have h₂ := hn z hz
      fin_cases i <;> fin_cases j <;> simp [bit] at h h₁ h₂ <;> linarith
  · intro h z hz
    have h₁ := hp z hz
    have h₂ := hn z hz
    simp [bit, h z hz] at h₁ h₂
    linarith

theorem both_charged (hp : (charged t 0).Nonempty) (hn : (charged t 1).Nonempty)
    {z} (hz : z ∈ t) (hb : z 1 = 0) : z 0 = 0 := by
  obtain ⟨i, hi⟩ := hp
  obtain ⟨j, hj⟩ := hn
  have h₁ := charged_eq t hi hz
  have h₂ := charged_eq t hj hz
  simp [bit, hb] at h₁ h₂
  linarith

theorem card_tri_le (c : Fin 2) :
    (tri t c).card ≤ if axisZero t 1 then 2 else 1 := by
  split_ifs with h
  · exact card_le_univ _
  apply card_le_one.mpr
  intro i hi j hj
  by_contra hne
  apply h
  intro z hz
  have h₁ := tri_eq t hi hz
  have h₂ := tri_eq t hj hz
  fin_cases i <;> fin_cases j <;> simp [bit] at hne h₁ h₂ <;> linarith

theorem card_charged_le (d : Fin 2) :
    (charged t d).card ≤ if axisZero t 1 then 3 else 1 := by
  split_ifs with h
  · exact card_le_univ _
  apply card_le_one.mpr
  intro i hi j hj
  by_contra hne
  apply h
  intro z hz
  have h₁ := charged_eq t hi hz
  have h₂ := charged_eq t hj hz
  fin_cases i <;> fin_cases j <;> simp [symWeight] at hne h₁ h₂ <;> linarith

def opposite : Weight → Weight
  | .inl (a,b,c) => .inl (1-a,1-b,1-c)
  | .inr (a,b,d) => .inr (1-a,2-b,1-d)

theorem diagValue_opposite (z : Diagonal) (w : Weight) :
    diagValue z (opposite w) = -diagValue z w := by
  rcases w with ⟨a,b,c⟩ | ⟨a,b,c⟩ <;> fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [opposite, diagValue, bit, symWeight] <;> ring

theorem zeroWeight_opposite (w : Weight) : zeroWeight t (opposite w) ↔ zeroWeight t w := by
  simp [zeroWeight, diagValue_opposite]

theorem count_pairs :
    (fixedWeights t).card =
      2 * ((tri t 0).card + (tri t 1).card + (charged t 0).card + (charged t 1).card) := by
  have h₁ (b c : Fin 2) :
      zeroWeight t (.inl (1, b, c)) ↔ zeroWeight t (.inl (0, 1-b, 1-c)) :=
    (zeroWeight_opposite t (.inl (1, b, c))).symm
  have h₂ (b : Fin 3) (d : Fin 2) :
      zeroWeight t (.inr (1, b, d)) ↔ zeroWeight t (.inr (0, 2-b, 1-d)) :=
    (zeroWeight_opposite t (.inr (1, b, d))).symm
  simp only [fixedWeights, tri, charged, card_filter, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, h₁, h₂]
  simp only [sub_zero, sub_self, show (2 : Fin 3) - 1 = 1 by decide]
  ring

/-- Coordinates needed to reconstruct every diagonal in t. -/
def keep : Fin 4 → Prop :=
  ![¬axisZero t 0 ∧ ¬((charged t 0).Nonempty ∧ (charged t 1).Nonempty),
    ¬axisZero t 1,
    ¬axisZero t 2 ∧ ¬((tri t 0).Nonempty ∨ (tri t 1).Nonempty),
    ¬((charged t 0).Nonempty ∨ (charged t 1).Nonempty)]

def restrictDiag : t →ₗ[ℝ] ({k // keep t k} → ℝ) where
  toFun z k := z.val k.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrict_injective : Function.Injective (restrictDiag t) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨z, hz⟩ h
  have hk (k) (he : keep t k) : z k = 0 := congrFun h ⟨k, he⟩
  have hb : z 1 = 0 := by
    by_cases he : axisZero t 1
    · exact he z hz
    · exact hk 1 he
  have ha : z 0 = 0 := by
    by_cases he : axisZero t 0
    · exact he z hz
    by_cases hd : (charged t 0).Nonempty ∧ (charged t 1).Nonempty
    · exact both_charged t hd.1 hd.2 hz hb
    · exact hk 0 ⟨he, hd⟩
  have hc : z 2 = 0 := by
    by_cases he : axisZero t 2
    · exact he z hz
    by_cases ht : (tri t 0).Nonempty ∨ (tri t 1).Nonempty
    · rcases ht with ⟨i, hi⟩ | ⟨i, hi⟩ <;> simpa [ha, hb, bit] using tri_eq t hi hz
    · exact hk 2 ⟨he, ht⟩
  have hd : z 3 = 0 := by
    by_cases ht : (charged t 0).Nonempty ∨ (charged t 1).Nonempty
    · rcases ht with ⟨i, hi⟩ | ⟨i, hi⟩ <;> simpa [ha, hb, bit] using charged_eq t hi hz
    · exact hk 3 ht
  apply Subtype.ext
  funext k
  fin_cases k <;> assumption

theorem dimension_le : Module.finrank ℝ t ≤
    (if keep t 0 then 1 else 0) + (if keep t 1 then 1 else 0) +
    (if keep t 2 then 1 else 0) + (if keep t 3 then 1 else 0) := by
  have h := LinearMap.finrank_le_finrank_of_injective (restrict_injective t)
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_subtype, card_filter,
    Fin.sum_univ_four] at h
  exact h

theorem count_tri :
    (tri t 0).card + (tri t 1).card + (if keep t 2 then 1 else 0) ≤
      (if axisZero t 1 then 2 else if axisZero t 0 then 2 else 1) +
        (if axisZero t 2 then 2 else 0) := by
  have h₀ := card_tri_le t 0
  have h₁ := card_tri_le t 1
  have he := both_tri t
  rw [show keep t 2 = (¬axisZero t 2 ∧ ¬((tri t 0).Nonempty ∨ (tri t 1).Nonempty)) from rfl]
  simp only [← card_pos] at he ⊢
  grind

theorem count_charged :
    (charged t 0).card + (charged t 1).card + (if keep t 0 then 1 else 0) +
      (if keep t 3 then 1 else 0) ≤
        if axisZero t 1 then (if axisZero t 0 then 6 else 4) else 2 := by
  have h₀ := card_charged_le t 0
  have h₁ := card_charged_le t 1
  have he (hp : (charged t 0).Nonempty) (hn : (charged t 1).Nonempty)
      (h : axisZero t 1) : axisZero t 0 := fun z hz => both_charged t hp hn hz (h z hz)
  rw [show keep t 0 = (¬axisZero t 0 ∧ ¬((charged t 0).Nonempty ∧
    (charged t 1).Nonempty)) from rfl,
    show keep t 3 = ¬((charged t 0).Nonempty ∨ (charged t 1).Nonempty) from rfl]
  simp only [← card_pos] at he ⊢
  grind

/-- Half the fixed-space dimension is at most the centralizer dimension
minus the diagonal stabilizer dimension. -/
theorem fixed_weight_bound :
    (fixedWeights t).card + 2 * Module.finrank ℝ t ≤ 2 * (4 + 2 * (freeFactors t).card) := by
  have hT := count_tri t
  have hD := count_charged t
  have hd := dimension_le t
  rw [count_pairs, freeFactors, card_filter, Fin.sum_univ_three]
  change _ ≤ 2 * (4 + 2 * ((if axisZero t 0 then 1 else 0) +
    (if axisZero t 1 then 1 else 0) + (if axisZero t 2 then 1 else 0)))
  rw [show keep t 1 = ¬axisZero t 1 from rfl] at hd
  grind

end
end Yamabe.MomentMap

end

end OAI
