module

public import OAI.NumberTheory.RankCircuits.XL.Cross.Clip
public import OAI.NumberTheory.RankCircuits.XL.Cross.Mark
public import OAI.NumberTheory.RankCircuits.XL.Cross.Readout

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Cross
open Auto
open scoped OnePoint

open Classic
open Nat (Primes)

variable {p : Primes} {t : Primes → ℤ_[p]} {s : SymH p t} {k : KA}

def two : Primes := ⟨2, Nat.prime_two⟩

local notation "F₂" => ZMod two.val
local notation "pt" => ((1 : F₂) : Hue two)

private theorem neg_one : (-1 : F₂) = 1 := by decide

private theorem zero_or_one (z : F₂) : z = 0 ∨ z = 1 := by
  have h : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  exact h _

private theorem shades (x : Hue two) : x = ∞ ∨ x = ↑(0 : F₂) ∨ x = pt := by
  cases x using OnePoint.rec with
  | infty => exact Or.inl rfl
  | coe z => simp only [OnePoint.coe_ne_infty, false_or, OnePoint.coe_eq_coe]; exact zero_or_one z

theorem red_chip (k : KA) (x : P) :
    Red two (ig k) x ↔ chip two (k two) • (∞ : Hue two) = shade two x := by
  rw [Red, hue_compact, inv_smul_eq_iff, eq_comm]

/-- Both ends of the diagonal chord red at k. -/
def Aimed (k : KA) : Prop :=
  chip two (k two) • (∞ : Hue two) = pt

theorem Aimed.right (hk : Aimed k) : Red two (ig k) o₁ := by
  rw [red_chip, shade_one]; exact hk

theorem Aimed.left (hk : Aimed k) : Red two (ig k) o₋ := by
  rw [red_chip, shade_neg, neg_one]; exact hk

theorem aimed_of_jumpN (h : jumpN two k s ≠ 0) : Aimed k := by
  obtain ⟨h₀,hi⟩ := jumpN_blue two h
  rcases shades (chip two (k two) • ∞) with e|e|e
  · exact (hi ((red_chip ..).mpr (e.trans (shade_infty _).symm))).elim
  · exact (h₀ ((red_chip ..).mpr (e.trans (shade_zero _).symm))).elim
  · exact e

theorem readout_of_jumpN (h : jumpN two k s ≠ 0) :
    readout k o₋ o₁ s ≠ 0 := by
  have hk := aimed_of_jumpN h
  rw [jumpN_apply, jump_full _ _ _ hk.left hk.right] at h
  rw [readout_apply]
  intro e
  apply h
  rw [e, map_zero]

private theorem diagonal_two :
    ink F₂ diagonal.mat = !![1,1;1,1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagonal, neg_one]

private theorem fixes_diag (g : GL2 F₂) (h : g • pt = pt) :
    g.mat * ink F₂ diagonal.mat = ink F₂ diagonal.mat := by
  rw [GL2.smul_coe, mul_one, mul_one] at h
  have hd : g.c + g.d = 1 := (zero_or_one _).resolve_left (by
    intro e; rw [e, ratio_zero] at h; exact OnePoint.coe_ne_infty _ h.symm)
  rw [hd, ratio_one, OnePoint.coe_eq_coe] at h
  rw [diagonal_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h, hd]

theorem mark_odd {B : ℕ} (hB : 2 ≤ B) {M : Mat ℤ} (hm : Clean B M)
    (hk : Aimed k) (h : Aimed (clipped B M * k)) (i : Fin 4) :
    res two.val (mark M) i = 1 := by
  rw [Aimed, Pi.mul_apply, map_mul, mul_smul, hk] at h
  have e := fixes_diag _ h
  rw [chip, GL2.mat_map, clipped_small hm (q := two) hB, map_ink, ← map_mul] at e
  change (mark M i : F₂) = _
  rw [mark_apply, ← congrFun (pack_ink F₂ _) i, e, diagonal_two]
  fin_cases i <;> simp [neg_one]

end OAI.NumberTheory.RankCircuits.XL.Cross
