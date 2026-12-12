module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.FrameConstruction
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Radicals.Branches
public import OAI.NumberTheory.Transcendence.Schanuel.MatrixHeight.Basic
import OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.TransportComposition
import OAI.NumberTheory.Transcendence.PadicSchanuel.Radicals.SmallDivisors
import OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.Monodromy
import Mathlib.Algebra.Group.ForwardDiff

/-!
# Fourier blocks for shear operators

The Fourier components vanish on sufficiently high finite differences in the radical
coordinates. The bounds for the remaining components are independent of the number of
labels.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.HeightBounds.FourierTruncation

open OAI.LinearAlgebra.Matrix (truncatedMul translateJet truncatedMul_apply)

open OAI.Analysis.Fourier

open FourierFrames OAI.NumberTheory.Transcendence.Schanuel Matrix PowerSeries
open Polylogarithm (Shape)
open scoped Kronecker

variable {N : ℕ} [NeZero N] {s : Shape} {c : s.Code} {q : s.Q}
variable {Y J : Type} [DecidableEq Y] [Fintype Y] [DecidableEq J] [Fintype J]
variable {ζ : ℂ}

/-! ## Differences -/

private def tap (n : ℕ) (b : ZMod N) : ZMod N → ZMod N :=
  Radicals.cyclicDifference^[n] (fun t => Pi.single t 1) b

private lemma tap_dot (n) (b : ZMod N) (j : ZMod N → ZMod N) :
    tap n b ⬝ᵥ j = Radicals.cyclicDifference^[n] j b := by
  induction n generalizing b with
  | zero => simp [tap]
  | succ n ih =>
    have step : tap (n+1) b = tap n (b+1) - tap n b := by
      rw [tap, Function.iterate_succ_apply']
      rfl
    rw [step, sub_dotProduct, ih, ih, Function.iterate_succ_apply']
    rfl

/-- A surviving shear frequency has vanishing high differences sheetwise. -/
lemma diff_eq_zero {play : GL s.Wire (ZMod N) →* Equiv.Perm Y}
    (hζ : IsPrimitiveRoot ζ N)
    {j : s.Sheet c q (ZMod N) → ZMod N}
    (h : spectralProjector ζ (sheetAction play c q) j ≠ 0)
    (a : s.active c q) :
    Radicals.cyclicDifference^[s.R] (fun b => j (a,b)) = 0 := by
  funext b
  rw [← tap_dot]
  let δ : s.Sheet c q (ZMod N) → ZMod N :=
    fun e => if e.1 = a then tap s.R b e.2 else 0
  have hg : s.G c q δ = 1 := by
    apply s.G_eq_one_of_moments
    intro a' k hk
    by_cases h : a' = a
    · simp only [δ, ite_eq_left h]
      change tap s.R b ⬝ᵥ (fun x => x^k) = 0
      rw [tap_dot]
      exact congrFun (fwdDiff_iter_pow_eq_zero_of_lt hk) b
    · simp [δ, h]
  have hp : sheetAction play c q δ = 1 := by rw [sheetAction, hg, map_one]
  have hz : j ⬝ᵥ δ = 0 := by
    by_contra hn
    exact h (spectralProjector_eq_zero hζ (sheetAction_add play c q) hp hn)
  rw [dotProduct_comm, dotProduct, Fintype.sum_prod_type] at hz
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)] at hz
  · simpa only [δ, ite_true, Pi.zero_apply, dotProduct] using hz
  · intro a' _ h
    simp [δ, h]

/-! ## Signed frequencies -/

def freq (rev : Bool) (j : ZMod N) : ℤ := if rev then -(j.val : ℤ) else j.val

lemma freq_lt (rev) (j : ZMod N) : (freq rev j).natAbs < N := by
  unfold freq
  split
  · rw [Int.natAbs_neg, Int.natAbs_natCast]
    exact j.val_lt
  · rw [Int.natAbs_natCast]
    exact j.val_lt

lemma diff_freq {j : ZMod N → ZMod N} {n} (h : Radicals.cyclicDifference^[n] j = 0) (rev) :
    Radicals.cyclicDifference^[n] (fun b => (freq rev (j b) : ZMod N)) = 0 := by
  cases rev
  · simpa [freq] using h
  · have : (fun b => (freq true (j b) : ZMod N)) = (-1 : ZMod N) • j := by
      ext b
      simp [freq]
    rw [this]
    exact (fwdDiff_iter_const_smul 1 (-1 : ZMod N) j n).trans
      (show (-1 : ZMod N) • Radicals.cyclicDifference^[n] j = 0 by rw [h, smul_zero])

/-! ## Static beam charge -/

/-- Loose setup fee. -/
def beamCost (J : Type) [Fintype J] (N : ℕ) : ℝ :=
  Fintype.card J + (N : ℝ) ^ Fintype.card J

omit [NeZero N] [DecidableEq J] in
lemma beamCost_nonneg : 0 ≤ beamCost J N := by
  unfold beamCost
  positivity

lemma pays_beam (v : Places.Place) {b : ℝ} (ha : v.a ≤ b) (hb : |v.log N| ≤ b)
    (hζ : IsPrimitiveRoot ζ N) (P : (J → ZMod N) → Equiv.Perm Y) (j) :
    MatrixHeight.LocalBound v (b * beamCost J N) (spectralProjector ζ P j) := by
  have term (d : J → ZMod N) :
      MatrixHeight.LocalBound v (0 + 0) ((ζ ^ (-(j ⬝ᵥ d)).val) • (P d).pmat ℂ) :=
    MatrixHeight.LocalBound.smul (MatrixHeight.LocalBound.permMatrix (P d)⁻¹)
      (by rw [map_pow, Radicals.abs_primitive hζ, one_pow, Real.exp_zero])
  have norm : v.abv (Fintype.card (J → ZMod N) : ℂ)⁻¹ ≤ Real.exp (b * Fintype.card J) := by
    apply (v.abv_le_exp_log _).trans
    rw [Real.exp_le_exp, v.log_inv, Fintype.card_fun, ZMod.card, Nat.cast_pow, v.log_pow,
      ← mul_neg, mul_comm b]
    exact mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hb) (Nat.cast_nonneg _)
  apply ((MatrixHeight.LocalBound.sum fun d _ => term d).smul norm).mono
  rw [beamCost, mul_add, add_zero, add_zero, Finset.card_univ, Fintype.card_fun, ZMod.card,
    Nat.cast_pow, mul_comm b (_ ^ _)]
  gcongr
  · exact v.a_nonneg
  · exact Real.log_le_self (by positivity)

/-! ## Cell decomposition -/

variable {D : ℕ}

abbrev Block (D : ℕ) (Y : Type) := Matrix (Fin D × Y) (Fin D × Y) ℂ

/-- Install one label-matrix at one pair of modes. -/
def tile (i l : Fin D) (A : Matrix Y Y ℂ) : Block D Y :=
  single i l (1 : ℂ) ⊗ₖ A

omit [DecidableEq Y] [Fintype Y] in
lemma tile_zero (i l : Fin D) : tile i l (0 : Matrix Y Y ℂ) = 0 := by simp [tile]

omit [DecidableEq Y] [Fintype Y] in
lemma map_tile (σ : ℂ →+* ℂ) (i l : Fin D) (A : Matrix Y Y ℂ) :
    (tile i l A).map σ = tile i l (A.map σ) := by
  ext
  simp [tile, single, apply_ite σ]

lemma pays_tile {v : Places.Place} {b : ℝ} {A : Matrix Y Y ℂ} (h : MatrixHeight.LocalBound v b A) (i l : Fin D) :
    MatrixHeight.LocalBound v b (tile i l A) := by
  have hs : MatrixHeight.LocalBound v 0 (single i l (1 : ℂ)) := by
    cases v with
    | arch σ => simp [MatrixHeight.LocalBound, Matrix.l2_opNorm_single]
    | fin w =>
      intro i' l'
      by_cases e : i = i' ∧ l = l' <;> simp [single, e]
  simpa only [tile, zero_add] using hs.kronecker h

/-- Keep a single mode-mode cell of a matrix. -/
def cell (i l : Fin D) (A : Block D Y) : Block D Y :=
  Matrix.of fun x y => if i = x.1 ∧ l = y.1 then A x y else 0

omit [DecidableEq Y] [Fintype Y] in
lemma sum_cell (A : Block D Y) : ∑ i, ∑ l, cell i l A = A := by
  ext
  simp [cell, Matrix.sum_apply, ite_and]

omit [Fintype Y] in
lemma cell_shift (i l : Fin D) (x : ℂ) :
    cell i l (translateJet Y D x) =
      ((l.val.choose i.val : ℂ) * x^(l.val - i.val)) • tile i l 1 := by
  ext a b
  by_cases h : i = a.1 ∧ l = b.1
  · obtain ⟨rfl,rfl⟩ := h
    simp [cell, translateJet, MumfordTate.L.shiftMatrix, tile]
  · simp [cell, tile, single, h]

/-- Toe of a cord, possibly inverted variables. -/
def cordToe (D : ℕ) (ζ : ℂ) (P : (J → ZMod N) → Equiv.Perm Y)
    (rev : Bool) (v : J → ℂ⟦X⟧ˣ) : Block D Y :=
  truncatedMul D (characterMatrix ζ P (fun t => if rev then (v t).val⁻¹ else (v t).val))

def amplitude (rev : Bool) (v : J → ℂ⟦X⟧ˣ) (j : J → ZMod N) (n : ℕ) : ℂ :=
  coeff n (∏ t, v t ^ freq rev (j t)).val

omit [NeZero N] in
private lemma val_freq (rev : Bool) (u : ℂ⟦X⟧ˣ) (j : ZMod N) :
    (u ^ freq rev j).val = (if rev then u.val⁻¹ else u.val) ^ j.val := by
  have hv : u.val⁻¹ = (u⁻¹).val := by
    exact left_inv_eq_right_inv
      (PowerSeries.inv_mul_cancel _ (u.isUnit.map constantCoeff).ne_zero) u.val_inv
  unfold freq
  split
  · rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, hv]
  · rw [zpow_natCast, Units.val_pow_eq_pow_val]

omit [Fintype Y] in
lemma cell_cordToe (ζ : ℂ) (P : (J → ZMod N) → Equiv.Perm Y)
    (rev : Bool) (v : J → ℂ⟦X⟧ˣ) (i l : Fin D) :
    cell i l (cordToe D ζ P rev v) =
      if l.val ≤ i.val then ∑ j, amplitude rev v j (i.val - l.val) • tile i l (spectralProjector ζ P j)
      else 0 := by
  ext a b
  by_cases h : i = a.1 ∧ l = b.1
  · obtain ⟨rfl,rfl⟩ := h
    simp only [cell, of_apply, and_self, ite_true, cordToe, truncatedMul_apply]
    split
    · simp only [characterMatrix, Matrix.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      cases rev <;> simp [coeff_mul_C, tile, amplitude, val_freq]
    · rfl
  · simp only [cell, of_apply, ite_eq_right h]
    split
    · simp [Matrix.sum_apply, tile, single, h]
    · rfl

end OAI.NumberTheory.Transcendence.PadicSchanuel.HeightBounds.FourierTruncation
