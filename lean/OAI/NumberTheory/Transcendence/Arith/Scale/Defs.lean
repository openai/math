module

public import OAI.NumberTheory.Transcendence.Basic
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Sequence fields at a given scale (P4)

Following P4 Section `sec:4`, we encode extraordinarily small values as
zeros in a new field. The field consists of sequences of controlled growth modulo
sequences smaller than every exponential in the scale, with bounds interpreted
on sets large for the ultrafilter.

**Representation convention:** we use a copy of `ℂ` also for this field. Indeed
it is algebraically closed of cardinality continuum. We use an isomorphism
identifying constant sequences of algebraic numbers with the corresponding
algebraic numbers. **Do not** identify general complex numbers with classes
of constant sequences: use the explicit map `σ.ι`.

The structure `Scale` bundles a choice of scale, ultrafilter and presentation
of the quotient as just described; `ScaleExistence` asserts availability for
every sequence and ultrafilter as in P4. The presentation is by the map
`σ.valSeq` which on moderate sequences is a surjective ring hom with exactly
the kernel in P4. Also bundled are data such as `σ.S` for the field of small
parameters, precisely specified as part of this presentation.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Arith
open Filter

section Predicates

variable (h : ℕ → ℕ) (ultra : Ultrafilter ℕ)

/-- Representatives for the sequence quotient. -/
def ScaleModerate (z : ℕ → ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in ultra, ‖z n‖ ≤ (2 : ℝ) ^ (C * h n)

/-- Representatives of zero in the sequence quotient. -/
def ScaleNegligible (z : ℕ → ℂ) : Prop :=
  ∀ C : ℝ, 0 < C → ∀ᶠ n in ultra, ‖z n‖ < (2 : ℝ) ^ (-C * h n)

/-- The small parameters of P4 are classes admitting light representatives:
values in some fixed number field, logarithmic heights O(h), on a large set.
We use natural log in the height, giving the same O(h) as base two. -/
def ScaleLight (z : ℕ → ℂ) : Prop :=
  ∃ (F : IntermediateField ℚ ℂ), NumberField F ∧ ∃ C : ℝ, 0 < C ∧
    ∀ᶠ n in ultra, z n ∈ F ∧ height (z n) ≤ C * h n

/-- Variant allowing varying number fields of bounded degree. -/
def ScaleLight' (z : ℕ → ℂ) : Prop :=
  ∃ (d : ℕ) (C : ℝ), 0 < C ∧ ∀ᶠ n in ultra,
    IsAlgebraic ℚ (z n) ∧ (minpoly ℚ (z n)).natDegree ≤ d ∧ height (z n) ≤ C * h n

end Predicates

/-- Scale data with a presentation of the sequence field and small parameter fields. -/
structure Scale where
  h : ℕ → ℕ
  pos : ∀ n, 0 < h n
  tends : Tendsto h atTop atTop
  ultra : Ultrafilter ℕ
  ultra_free : (ultra : Filter ℕ) ≤ atTop

  /-- Quotient map, with unspecified values on non-moderate sequences. -/
  valSeq : (ℕ → ℂ) → ℂ
  valSeq_add {x y} : ScaleModerate h ultra x → ScaleModerate h ultra y →
    valSeq (x + y) = valSeq x + valSeq y
  valSeq_mul {x y} : ScaleModerate h ultra x → ScaleModerate h ultra y →
    valSeq (x * y) = valSeq x * valSeq y
  valSeq_surj (w : ℂ) : ∃ x, ScaleModerate h ultra x ∧ valSeq x = w
  valSeq_eq_zero {x} : ScaleModerate h ultra x →
    (valSeq x = 0 ↔ ScaleNegligible h ultra x)

  /-- Embedding by constant sequences; by convention fixes the algebraic numbers. -/
  ι : ℂ →ₐ[qbar] ℂ
  valSeq_const (x : ℂ) : valSeq (fun _ ↦ x) = ι x

  /-- Involution induced by conjugation. -/
  conj : ℂ ≃+* ℂ
  conj_spec {x} : ScaleModerate h ultra x →
    conj (valSeq x) = valSeq (fun n ↦ star (x n))

  /-- Small parameters (P4 S). -/
  S : IntermediateField qbar ℂ
  S_spec (w : ℂ) :
    w ∈ S ↔ ∃ x, ScaleLight h ultra x ∧ ScaleModerate h ultra x ∧ valSeq x = w

  /-- Allowing varying number fields (P4 S'). -/
  S' : IntermediateField qbar ℂ
  S'_spec (w : ℂ) :
    w ∈ S' ↔ ∃ x, ScaleLight' h ultra x ∧ ScaleModerate h ultra x ∧ valSeq x = w

namespace Scale

variable (σ : Scale)

abbrev Moderate := ScaleModerate σ.h σ.ultra
abbrev Negligible := ScaleNegligible σ.h σ.ultra
abbrev Light := ScaleLight σ.h σ.ultra
abbrev Light' := ScaleLight' σ.h σ.ultra

/-- `σ.Rep x w` says `x` represents `w` in the sequence quotient. -/
def Rep (x : ℕ → ℂ) (w : ℂ) : Prop := σ.Moderate x ∧ σ.valSeq x = w

end Scale

/-- Availability of the sequence field presentation for every scale and ultrafilter. -/
def ScaleExistence : Prop :=
  ∀ (h : ℕ → ℕ), (∀ n, 0 < h n) → Tendsto h atTop atTop →
  ∀ ultra : Ultrafilter ℕ, (ultra : Filter ℕ) ≤ atTop →
    ∃ σ : Scale, σ.h = h ∧ σ.ultra = ultra

end OAI.NumberTheory.Transcendence.Arith
