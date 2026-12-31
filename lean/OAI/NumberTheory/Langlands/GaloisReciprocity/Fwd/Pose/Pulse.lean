module

public import OAI.MeasureTheory.Langlands.ProductOrZero

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.SlotTape.Cheap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Evaluation
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Pose recovery input

Repackages sector output. Also a version for evaluation-dependent responses.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose

open ArithmeticIntersections
open scoped Ac

variable {R : Arith} {P : PrimePlaces R}

/-- Raw data for pose recovery: a compact marker space `M`, realized as unit vectors
in finite-dimensional complex Hilbert space `V`; scalar tapes `τ` with measurements
in `M` at every positive integer width; prescribed one-step response `ρ`. -/
structure Pulse (P : PrimePlaces R) (M V : Type) [MeasurableSpace M] (L : ℝ) where
  U : Set Nat.Primes
  u : M → V
  τ : ℕ → SlotTape R L M
  σ : Measure M
  q : Probe L
  ρ : (p : Nat.Primes) → (P.place p).Eval → ℂ

namespace Pulse

open MeasureTheory.Langlands

variable {M V : Type} [MeasurableSpace M] [MetricSpace M]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompactSpace M] [BorelSpace M] [FiniteDimensional ℂ V]
  {L : ℝ}
variable (c : Pulse P M V L)

def K (x y : M) : ℂ := ⟪c.u x, c.u y⟫_ℂ

def law : Measure ℂ := mapOrZero (fun a => c.K a.1 a.2) (prodOrZero c.σ c.σ)

omit [FiniteDimensional ℂ V] in
lemma law_eq_map [SFinite c.σ] (hc : Continuous (fun a : M × M => c.K a.1 a.2)) :
    c.law = (c.σ.prod c.σ).map (fun a => c.K a.1 a.2) := by
  rw [law, prodOrZero_eq_prod, mapOrZero_eq_map hc.measurable.aemeasurable]

/-- A set containing the kernel on the lens (at evaluation `e`, displacement `j`).
Used for closed sets only. -/
def Bound (p : Nat.Primes) (e : (P.place p).Eval) (j : ℤ) (S : Set ℂ) : Prop :=
  ∀ (d) {B C r}, (c.τ d).Reads c.U p j B C r →
    e.len (((c.τ d).lensPair P p r B C).cell {a | c.K a.1 a.2 ∉ S}).obj = 0

/-- Pose recovery input. -/
structure Valid : Prop extends SlotTower P c.U c.τ c.σ where
  cofinite : c.U ∈ Filter.cofinite
  horizon : Horizon c.U
  continuous : Continuous c.u
  injective : Function.Injective c.u
  norm : ∀ x, ‖c.u x‖ = 1
  span : Submodule.span ℂ (range c.u) = ⊤
  support : c.σ.support = univ
  probe : c.q.Valid
  cheap : ∀ d, (c.τ d).Cheap c.σ c.q
  meas (p) : p ∈ c.U → Measurable (c.ρ p)
  plus (p e) : c.Bound p e 1 {c.ρ p e}
  minus (p e) : c.Bound p e (-1) {conj (c.ρ p e)}
  iid (a b : ℝ) : a < b → ∀ f : ℂ → ℝ, Continuous f → (∃ C, ∀ z, |f z| ≤ C) →
    Tendsto (fun n => ∑ p ∈ primesIn c.U a b n, weightP p * ∫ e, f (c.ρ p e) ∂(P.place p).law)
      (c.q.innerU : Filter ℤ) (𝓝 ((b - a) * ∫ z, f z ∂c.law))

end Pulse

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose
