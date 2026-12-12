module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.LSeries.Basic
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.MulChar.Lemmas

/-!
# Dirichlet L-value family indexing

The family for paper 2, thm:dirichlet. Positive modulus, primitive characters,
including conductor one. The parity is opposite to (−1)^n.

For paper 6 we include conjugation compatibility.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate

open DirichletCharacter

structure DLIndex where
  n : ℕ
  N : ℕ
  χ : DirichletCharacter ℂ N
  two_le : 2 ≤ n
  positive : 0 < N
  prim : χ.IsPrimitive
  parity : χ (-1) = (-1) ^ (n-1)

namespace DLIndex

abbrev Nontriv := {i : DLIndex // i.χ ≠ 1}

variable (i : DLIndex)

instance : NeZero i.N := ⟨i.positive.ne'⟩

def val : ℂ := LSeries (fun m => i.χ m) i.n

theorem one_lt_re : 1 < (i.n : ℂ).re := by
  rw [Complex.natCast_re]
  exact_mod_cast (show 1 < i.n from i.two_le)

theorem val_ne_zero : i.val ≠ 0 :=
  LSeries_ne_zero_of_one_lt_re _ i.one_lt_re

theorem hasSum : HasSum (fun m : ℕ => i.χ m / (m : ℂ)^i.n) i.val := by
  have hn : i.n ≠ 0 := Nat.ne_zero_of_lt (show 1 < i.n from i.two_le)
  have e : (fun m : ℕ => i.χ m / (m : ℂ)^i.n) = LSeries.term (fun m => i.χ m) i.n := by
    ext m : 1
    rw [LSeries.term_def]
    split
    · subst m
      simp [zero_pow hn]
    · rw [Complex.cpow_natCast]
  rw [e]
  exact (LSeriesSummable_of_one_lt_re _ i.one_lt_re).LSeriesHasSum

def conjugate : DLIndex :=
  { i with
    χ := i.χ⁻¹
    prim := (conductor_inv _).trans i.prim
    parity := by rw [← MulChar.star_apply', i.parity]; simp }

@[simp]
theorem conjugate_conjugate : i.conjugate.conjugate = i := by
  rcases i with ⟨n, N, χ, hn, hN, hprim, hparity⟩
  have hχ : χ⁻¹⁻¹ = χ := by
    ext a
    rw [← MulChar.star_apply', ← MulChar.star_apply', star_star]
  have equal {a b : DirichletCharacter ℂ N} {ha : a.IsPrimitive} {hb : b.IsPrimitive}
      {pa : a (-1) = (-1) ^ (n - 1)} {pb : b (-1) = (-1) ^ (n - 1)} (e : a = b) :
      DLIndex.mk n N a hn hN ha pa = DLIndex.mk n N b hn hN hb pb := by subst b; rfl
  exact equal hχ

theorem val_conjugate :
    i.conjugate.val = (starRingEnd ℂ) i.val := by
  apply i.conjugate.hasSum.unique
  simpa only [conjugate, MulChar.star_apply' i.χ, star_div₀, star_pow, star_natCast] using! i.hasSum.star

def Nontriv.conjugate (j : Nontriv) : Nontriv :=
  ⟨j.1.conjugate, fun h => j.2 (inv_eq_one.mp h)⟩

theorem Nontriv.conjugate_involutive : Function.Involutive Nontriv.conjugate :=
  fun j => Subtype.ext (conjugate_conjugate j.1)

theorem Nontriv.val_conjugate (j : Nontriv) :
    (Nontriv.conjugate j).1.val = (starRingEnd ℂ) j.1.val :=
  DLIndex.val_conjugate j.1

/-! ## Catalan's constant -/

/-- The nontrivial character mod 4. -/
def four : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

theorem four_neg_one : four (-1) = -1 := by
  change ((ZMod.χ₄ (-1) : ℤ) : ℂ) = -1
  rw [show ZMod.χ₄ (-1) = -1 from by decide]
  simp

theorem four_ne_one : four ≠ 1 := by
  intro h
  have := four_neg_one
  rw [h, MulChar.one_apply isUnit_one.neg] at this
  norm_num at this

theorem four_not_factorsThrough : ¬ four.FactorsThrough 2 := by
  rintro ⟨h, χ, e⟩
  have eq := changeLevel_eq_cast_of_dvd χ h (-1)
  rw [← e, Units.val_neg, Units.val_one, four_neg_one,
     show ((-1 : ZMod 4).cast : ZMod 2) = 1 by decide, map_one] at eq
  norm_num at eq

theorem four_isPrimitive : four.IsPrimitive := by
  rw [isPrimitive_def]
  by_contra hc
  apply four_not_factorsThrough
  refine FactorsThrough.mono _ four.factorsThrough_conductor ?_ (by decide)
  have hd := four.conductor_dvd_level
  have le := Nat.le_of_dvd (by decide) hd
  generalize four.conductor = c at *
  interval_cases c <;> first | contradiction | decide

/-- Index for Catalan's constant. -/
def catalan : Nontriv :=
  ⟨⟨2, 4, four, le_rfl, by decide, four_isPrimitive,
    by simpa using four_neg_one⟩, four_ne_one⟩

theorem catalan_hasSum :
    HasSum (fun m : ℕ => (-1 : ℂ)^m / (2*m+1)^2) catalan.1.val := by
  have hg : Function.Injective (fun m : ℕ => 2*m+1) := by
    intro a b e
    dsimp at e
    omega
  have h : HasSum (fun m : ℕ => ((ZMod.χ₄ m : ℤ) : ℂ) / (m:ℂ)^2) catalan.1.val :=
    catalan.1.hasSum
  rw [← hg.hasSum_iff] at h
  · convert h using 1
    ext m : 1
    rw [Function.comp_apply, ZMod.χ₄_eq_neg_one_pow (by omega),
      show (2*m+1)/2 = m by omega]
    push_cast
    rfl
  · intro m hm
    have hm' : 2*(m/2)+1 ≠ m := fun e => hm ⟨_, e⟩
    have he : m%2=0 := by omega
    rw [ZMod.χ₄_nat_eq_if_mod_four, ite_eq_left he, Int.cast_zero, zero_div]

theorem catalan_val_eq :
    catalan.1.val = ((∑' m : ℕ, (-1 : ℝ)^m / (2*m+1)^2 : ℝ) : ℂ) := by
  rw [← catalan_hasSum.tsum_eq, Complex.ofReal_tsum]
  push_cast
  rfl

end DLIndex
end OAI.NumberTheory.Transcendence.MixedTate
