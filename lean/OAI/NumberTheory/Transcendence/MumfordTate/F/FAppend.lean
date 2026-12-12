module

public import OAI.NumberTheory.Transcendence.MumfordTate.F.Line
public import OAI.NumberTheory.Transcendence.MumfordTate.Laurent.Basic
public import OAI.NumberTheory.Transcendence.Deep.Frob.Slope

/-!
# Extra measurement hypotheses used for Frobenius

For paper 1 §F. Least-common-denominator interface between

* geometry/crystalline measurement supply, and
* the change-of-jet-length simulation and Frobenius trace argument.

This is appended to measurement data specified by the L interfaces.
`CrystalGauge` is about the measurement core alone; `GoodModel` applies to the
whole cover at a level. Both are local at a prime `p`. No cross-condition on
these, or compatibility across primes, levels, etc. is needed. In particular
`GoodModel` doesn't need to mention the markings/idempotents on that cover.
-/

@[expose] public section
noncomputable section

open scoped LaurentSeries

namespace OAI.NumberTheory.Transcendence.Deep

variable {p : ℕ} [Fact p.Prime]
open scoped Polynomial

/-- Version of `slopeSubalgebra` using the `LaurentSeries`-scope diamond fix.
Prefer this in downstream code. -/
def slopeAlgebra (D : ℂ_[p][X]) : Subalgebra ℂ_[p] ℂ_[p]⸨X⸩ where
  carrier := {x | Slope D x}
  add_mem' := Slope.add
  mul_mem' := Slope.mul
  algebraMap_mem' := Slope.C

@[simp] lemma mem_slopeAlgebra {D : ℂ_[p][X]} {x : ℂ_[p]⸨X⸩} :
    x ∈ slopeAlgebra D ↔ Slope D x := Iff.rfl

end OAI.NumberTheory.Transcendence.Deep

namespace OAI.NumberTheory.Transcendence.MumfordTate.F

open Curves L Deep Matrix

variable {p : ℕ} [Fact p.Prime]

/-- Formal Frobenius pullback at the cusp. -/
def phi (p : ℕ) [Fact p.Prime] : ℂ_[p]⸨X⸩ →ₐ[ℂ_[p]] ℂ_[p]⸨X⸩ :=
  LaurentSeries.expand ⟨p, (Fact.out : p.Prime).pos⟩

/-- The map to Cp Laurent series on a cusp power series. -/
def cuspCp (p : ℕ) [Fact p.Prime] : PowerSeries ℚ →+* ℂ_[p]⸨X⸩ :=
  (HahnSeries.ofPowerSeries ℤ _).comp (PowerSeries.map (algebraMap ℚ _))

section Crystal

variable {T F : Type} [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]

structure IsCrystalGauge (C : Core T F) (A : GL T ℂ_[p])
    (M : GL (F ⊕ T) ℂ_[p]⸨X⸩) (μ : ℂ_[p]) : Prop where
  lowerLeft : M.val.toBlocks₂₁ = 0
  lowerRight : M.val.toBlocks₂₂ = A.val.map HahnSeries.C
  slope (i j) : Slope (C.QOver ℂ_[p]) (M.val i j)
  slope_inv (i j) : Slope (C.QOver ℂ_[p]) (M⁻¹.val i j)
  read : (cuspCp p ∘ C.rd) ᵥ* M.val = phi p ∘ cuspCp p ∘ C.rd
  write : M.val.toBlocks₁₁ *ᵥ (phi p ∘ cuspCp p ∘ C.wd) = μ • (cuspCp p ∘ C.wd)
  mu_ne_zero : μ ≠ 0

/--
There is a Frobenius gauge on `E`, with specified action `A` on the top quotient.
As in §F.5: respects reader and writer (the latter up to nonzero scalar), and
both directions satisfy the precision-linear pole slope bound at all non-cusp
punctures (expressed here as a clearing-denominators condition in Laurent series
at the cusp itself).

Unlike the manuscript the gauge here is allowed a fixed finite cusp pole. This
flexibility is useful for the measurement construction; the jet-length change can
clear these poles by scalar monomial multiplication.
-/
def CrystalGauge (C : Core T F) (A : GL T ℂ_[p]) : Prop :=
  ∃ M μ, IsCrystalGauge C A M μ

end Crystal

/-! ## Good étale model -/

open scoped TensorProduct

section

variable (B : Base) (O : Subring ℚ)

/-- Canonical map of coordinate rings when restricting coefficients. -/
instance : Algebra (B.Coord O) B.line.R :=
  (B.eval ((algebraMap ℚ B.line.R).comp O.subtype) B.line.t B.ordinary_line_t).toAlgebra

@[simp] lemma algebraMap_coord_t :
    algebraMap (B.Coord O) B.line.R (B.t O) = B.line.t :=
  B.eval_t _ _ _

@[simp] lemma algebraMap_coord_algebraMap (r : O) :
    algebraMap (B.Coord O) B.line.R (algebraMap O _ r) =
      algebraMap ℚ _ (r : ℚ) :=
  B.eval_algebraMap ((algebraMap ℚ B.line.R).comp O.subtype) _ _ _

end

/--
The cover of the punctured line extends finite étale over a model with
coefficient subring of ℚ not inverting p.
-/
def GoodModel (B : Base) (A : Cover B.line) (p : ℕ) : Prop :=
  ∃ O : Subring ℚ, ¬ IsUnit (p : O) ∧
  ∃ (R : Type) (_ : CommRing R) (_ : Algebra (B.Coord O) R),
    Module.Finite (B.Coord O) R ∧
    Algebra.Etale (B.Coord O) R ∧
    Nonempty (B.line.R ⊗[B.Coord O] R ≃ₐ[B.line.R] A)

end OAI.NumberTheory.Transcendence.MumfordTate.F
