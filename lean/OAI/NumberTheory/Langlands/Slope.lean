module

public import OAI.NumberTheory.Langlands.PlaceAbsoluteValues
public import Mathlib.Algebra.BigOperators.Expect

/-!
# Slopes and the associated fibers of embeddings
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

noncomputable section

variable {F : Type} [Field F] [NumberField F]
variable {A K : Type} [Field A] [NormedField K]

open Classical in
/-- Embeddings inducing the given place. -/
def FinPlace.labelFiber [CharZero A] (v : FinPlace F) (ι : A →+* K) : Finset (F →+* A) :=
  Finset.univ.filter fun τ ↦ ∀ x, ‖ι (τ x)‖ = v.toPlace.abv x

lemma FinPlace.mem_labelFiber [CharZero A] (v : FinPlace F) (ι : A →+* K) (τ : F →+* A) :
    τ ∈ v.labelFiber ι ↔ ∀ x, ‖ι (τ x)‖ = v.toPlace.abv x := by
  simp [labelFiber]

/-- Logarithmic slope with base `q`. Used especially with `ι` an abstract coefficient
embedding into a `p`-adic algebraic closure and `q` a power of `p`, so `q` itself has slope one.
Use on nonzero arguments. -/
def padSlope (q : ℝ) (ι : A →+* K) (x : A) : ℝ :=
  -Real.log ‖ι x‖ / Real.log q

section

variable (q : ℝ) (ι : A →+* K)

@[simp]
lemma padSlope_one : padSlope q ι 1 = 0 := by simp [padSlope]

lemma padSlope_mul {x y} (hx : x ≠ 0) (hy : y ≠ 0) :
    padSlope q ι (x * y) = padSlope q ι x + padSlope q ι y := by
  rw [padSlope, padSlope, padSlope, map_mul, norm_mul, Real.log_mul] <;>
    [ring; simp [hx]; simp [hy]]

lemma padSlope_inv (x) : padSlope q ι (x⁻¹) = -padSlope q ι x := by
  simp [padSlope, neg_div]

lemma padSlope_pow (x) (n : ℕ) : padSlope q ι (x ^ n) = n * padSlope q ι x := by
  rw [padSlope, padSlope, map_pow, norm_pow, Real.log_pow]
  ring

lemma padSlope_zpow (x) (n : ℤ) : padSlope q ι (x ^ n) = n * padSlope q ι x := by
  rw [padSlope, padSlope, map_zpow₀, norm_zpow, Real.log_zpow]
  ring

variable {q}

lemma padSlope_nonneg_iff (hq : 1 < q) (x) :
    0 ≤ padSlope q ι x ↔ ‖ι x‖ ≤ 1 := by
  rw [padSlope, le_div_iff₀ (Real.log_pos hq), zero_mul, neg_nonneg,
    Real.log_nonpos_iff (by positivity)]

lemma padSlope_eq_zero_iff (hq : 1 < q) {x} (hx : x ≠ 0) :
    padSlope q ι x = 0 ↔ ‖ι x‖ = 1 := by
  rw [padSlope, div_eq_zero_iff, or_iff_left (Real.log_pos hq).ne', neg_eq_zero]
  exact ⟨Real.eq_one_of_pos_of_log_eq_zero (norm_pos_iff.mpr <| by simp [hx]),
    fun h ↦ by rw [h, Real.log_one]⟩

end

end

end OAI.NumberTheory.Langlands
