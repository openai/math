module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Tape

/-!
# Fees of markers

Original and extracted versions: uniform on integer shifts (input) or
just along a probe and its opposite (output). Approximate pricing,
except scalar slots. Only rational boxes.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

open ArithmeticIntersections
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {U : Set Nat.Primes}
variable {X : Type} [MeasurableSpace X] {σ : Measure X}

namespace SlotTape

variable (t : SlotTape R L X)

/-- Proxy of specified precision and fee. -/
def Offer (B : Box L) (s : Set X) (error fee : ℝ) : Prop :=
  ∃ V ≤ t.slot B, rdist V ((t.mark B).cell s) ≤ error ∧ Paid t.base V fee

/-- Probe proxy at indicated precision. -/
def Efficient (σ : Measure X) (q : Probe L) (s : Set X) (ε : ℝ) (i : Probe.Index) : Prop :=
  t.Offer (q.high i) s (ε * (q.high i).mass)
    ((t.base.rank * σ.real s + ε) * q.beta i)

structure Cheap (σ : Measure X) (q : Probe L) : Prop where
  /-- Scalar slots cheaply available far left. -/
  scalar {B : Box L} : RatBox B → B.mass < t.width → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℤ in atTop, Paid t.base (t.slot (B.shift (-(n : ℝ)))) ε
  /-- Arbitrarily cheap approximations far left. -/
  left {B : Box L} {s : Set X} : RatBox B → B.mass < t.width → MeasurableSet s →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℤ in (q.innerU : Filter ℤ), t.Offer (B.shift (-(n : ℝ))) s ε ε
  right {B : Box L} {s : Set X} : RatBox B → B.mass < t.width → MeasurableSet s →
    ∀ ε : ℝ, 0 < ε → ∃ M, ∀ᶠ n : ℤ in (q.innerU : Filter ℤ),
      t.Offer (B.shift n) s ε (M * Real.exp n)
  efficient {s : Set X} : MeasurableSet s → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ i in q.flt, t.Efficient σ q s ε i

structure UniformCheap (σ : Measure X) (q : Probe L) : Prop where
  scalar {B : Box L} : RatBox B → B.mass < t.width →
    ∃ M, ∀ n : ℤ, Paid t.base (t.slot (B.shift n)) (M * Real.exp n)
  marker {B : Box L} {s : Set X} : RatBox B → B.mass < t.width → MeasurableSet s →
    ∀ ε : ℝ, 0 < ε → ∃ M, ∀ n : ℤ, t.Offer (B.shift n) s ε (M * Real.exp n)
  efficient {s : Set X} : MeasurableSet s → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ k in q.outer, ∀ n, t.Efficient σ q s ε (k,n)

end SlotTape
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
