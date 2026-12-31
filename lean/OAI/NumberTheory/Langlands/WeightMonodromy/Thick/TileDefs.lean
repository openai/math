module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thick
public import OAI.NumberTheory.Langlands.GField
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OKMod
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient

/-!
# Tile and ports

A port is a finite-place digit quotient family of regular size. The tile is
a particular port of given width, defined using the anchor prime. Its
`literal` is expanded using a centered integral basis, as in Paper 1.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thick

open ArithmeticIntersections

open Filter Topology NumberField

/-- An integral digit port. -/
@[ext]
structure Port (K : GField) where
  ideal : ℕ → Ideal (𝓞 K)
  properSize : ∀ j, ideal j ≠ ⊥
  regular : scale.Regular (fun j => 𝓞 K ⧸ ideal j)

namespace Port

variable {K : GField} (b : Port K)

abbrev cell (j : ℕ) := 𝓞 K ⧸ b.ideal j

instance (j : ℕ) : Finite (b.cell j) :=
  Ideal.finiteQuotientOfFreeOfNeBot _ (b.properSize j)

/-- Quotient map. -/
abbrev red (j : ℕ) : 𝓞 K →+* b.cell j :=
  Ideal.Quotient.mk _

lemma surjective_red (j : ℕ) : Function.Surjective (b.red j) :=
  Ideal.Quotient.mk_surjective

/-- Finite additive label family. -/
abbrev seq (j : ℕ) : ALab finiteKit := .ofFinite (b.cell j)

/-- Width: label rate per field degree. -/
def width : ℝ :=
  (limUnder U.f (fun j => logCard (b.cell j) / N j)) / K.d

end Port

variable (K : GField) (p : Nat.Primes) (D : ℝ)

/-- Number of `p`-adic digits in a tile. -/
def tileDepth (j : ℕ) : ℕ :=
  steps (D / Real.log (p : ℕ)) j

def tileModulus (j : ℕ) : ℕ+ :=
  ⟨(p : ℕ) ^ tileDepth p D j, pow_pos p.property.pos _⟩


/-- Positive log-prime. -/
lemma pos_log_prime : 0 < Real.log (p : ℕ) :=
  Real.log_pos (by exact_mod_cast p.property.one_lt)

lemma tendsto_tileDepth :
    Tendsto (fun j => (tileDepth p D j : ℝ) / N j) U.f
      (𝓝 (max D 0 / Real.log (p : ℕ))) := by
  rw [← max_div_div_right (pos_log_prime p).le, zero_div]
  exact tendsto_steps' _

lemma tendsto_tileModulus :
    Tendsto (fun j => Real.log (tileModulus p D j : ℕ) / N j) U.f (𝓝 (max D 0)) := by
  have h := (tendsto_tileDepth p D).mul_const (Real.log (p : ℕ))
  rw [div_mul_cancel₀ _ (pos_log_prime p).ne'] at h
  refine h.congr' (Eventually.of_forall fun j => ?_)
  change _ = Real.log (((p : ℕ)^tileDepth p D j : ℕ) : ℝ) / _
  rw [Nat.cast_pow, Real.log_pow]
  rw [div_mul_eq_mul_div]

lemma tendsto_logCard_ok :
    Tendsto (fun j => logCard (OKMod K (tileModulus p D j)) / N j) U.f
      (𝓝 (K.d * max D 0)) := by
  simp only [logCard, OKMod.card, Nat.cast_pow, Real.log_pow, mul_div_assoc]
  exact (tendsto_tileModulus p D).const_mul _

/-- The tile as an integral digit port. -/
def tile : Port K where
  ideal j := Ideal.span {((tileModulus p D j : ℕ) : 𝓞 K)}
  properSize j := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr (tileModulus p D j).property.ne'
  regular := LabScale.regular_of_tendsto (tendsto_logCard_ok K p D)


lemma tendsto_tile :
    Tendsto (fun j => logCard ((tile K p D).cell j) / N j) U.f
      (𝓝 (K.d * max D 0)) :=
  tendsto_logCard_ok ..

@[simp] lemma tile_width : (tile K p D).width = max D 0 := by
  rw [Port.width, (tendsto_tile K p D).limUnder_eq]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr K.d_pos.ne')

lemma tile_ideal (j : ℕ) :
    (tile K p D).ideal j = Ideal.span {((p : ℕ) : 𝓞 K) ^ tileDepth p D j} := by
  rw [← Nat.cast_pow]
  rfl

/-- The centered integer literal. -/
def literal (j : ℕ) : (tile K p D).cell j → 𝓞 K :=
  OKMod.rep (n := tileModulus p D j)

@[simp] lemma red_literal (j : ℕ) (x : (tile K p D).cell j) :
    (tile K p D).red j (literal K p D j x) = x :=
  OKMod.mk_rep (n := tileModulus p D j) x

end OAI.NumberTheory.Langlands.WeightMonodromy.Thick
