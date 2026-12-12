module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection.LocalPrices
public import OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison.Inequality


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection

open MeasureTheory ProbabilityTheory Filter Topology PeriodBounds ExactCosts
open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open scoped EmbeddingLaw OAI.Analysis.Harmonic

namespace ExactSelection

abbrev Stub (K : Type) [Field K] (b : ℕ) := (K →+* ℂ) × Thermal (tick b)

abbrev Test (K : Type) [Field K] (I Θ : Type) :=
  ∀ b : ℕ, I → Stub K b → Θ → Prop

variable {K : Type} [Field K] [NumberField K]
    {I Θ : Type} [MeasurableSpace Θ]
    (P : Prices K) (packet : I → Set (K →+* ℂ)) (μ : Measure Θ)

abbrev mass (i : I) := (sky K none).real (packet i)

abbrev Positive := ∀ i, 0 < mass packet i

abbrev fieldLaw (b) : Measure (Stub K b) :=
  (FieldComparison.archSheet (P.portion _ (tick_pos b))).joint none rfl

def Clear (t : Test K I Θ) (b : ℕ) : Prop :=
  ∀ i, MeasurableSet
    {z : Stub K b × Θ | z.1.1 ∈ packet i ∧ ¬ t b i z.1 z.2}

/-- Input bound per packet (no measurability required). -/
def Risk (t : Test K I Θ) (b : ℕ) (r : ℝ) : Prop :=
  ∀ i, HP ((fieldLaw P b).prod μ) (mass packet i * r)
    (fun z => z.1.1 ∈ packet i → t b i z.1 z.2)

variable (ref : Option I) (τ : ℝ)

/-- Outcome at packets with seats & prices v.
Guard seats to restrict to packets. -/
structure Win (t : Test K I Θ) (b : ℕ) (v : I → Stub K b) (θ : Θ) : Prop where
  valid (i) : (v i).1 ∈ packet i
  all : ref = none → HP μ τ (fun ψ => ∀ i, t b i (v i) ψ)
  one (j) : ref = some j → HP μ τ (t b j (v j)) ∧ (∀ i, t b i (v i) θ)

/-- Charge for success, after union over slots.
H: also charge sampled-phase test. -/
def loss (r : ℝ) : ℝ :=
  Nat.card I * r / τ + if ref.isSome then Nat.card I * r else 0

abbrev Stockpile (K : Type) [Field K] (b) :=
  (K →+* ℂ) → Thermal (tick b)

abbrev Seating (K : Type) [Field K] (I : Type) := I → (K →+* ℂ)

abbrev spools (i : I) : Measure (K →+* ℂ) :=
  (sky K none)[|packet i]

abbrev seated : Measure (Seating K I) :=
  Measure.infinitePi (spools packet)

abbrev Run (K : Type) [Field K] (I Θ : Type) (b) :=
  (Stockpile K b × Seating K I) × Θ

abbrev seats {b} (z : Stockpile K b × Seating K I) (i : I) : Stub K b :=
  (z.2 i, z.1 (z.2 i))

abbrev ranWon (t : Test K I Θ) (b : ℕ) (z : Run K I Θ b) : Prop :=
  Win packet μ ref τ t b (seats z.1) z.2

/-- Coherent global price draws. -/
structure Press where
  law (b) : Measure (Stockpile K b)
  prob (b) : IsProbabilityMeasure (law b)
  marginal (b σ) : MeasurePreserving (fun a => a σ) (law b)
    ((P.portion _ (tick_pos b)).law σ)
  coherent (b) : ∀ᵐ a ∂(law b), ∀ σ, a (mirror σ) = (a σ).conjugate

abbrev joint {P : Prices K} (p : Press P) (b) : Measure (Run K I Θ b) :=
  ((p.law b).prod (seated packet)).prod μ

variable (U : Ultrafilter ℕ)
abbrev bits := ℕ → Bool

open scoped Classical in
abbrev recordWin (t : ℕ → Test K I Θ) (b : ℕ) (z : Run K I Θ b) : bits :=
  fun n => decide (ranWon packet μ ref τ (t n) b z)

/-- Achievement of frequent successes. Explicit limiting bit law.
No assertion of independence among the bits.
`r` input risk on each packet. -/
structure PrintRun (p : Press P) (t : ℕ → Test K I Θ) (r : ℝ) where
  page : Book P U
  in_stock (b) : (fun σ => page.oil σ b) ∈ (p.law b).support
  seat : Seating K I
  here (i) : seat i ∈ packet i
  phase : ℕ → Θ
  record : bits
  law (b : ℕ) : ProbabilityMeasure bits
  spec (b : ℕ) : (law b).toMeasure =
    (joint packet μ p b).map (recordWin packet μ ref τ t b)
  measurable (b : ℕ) : Measurable (recordWin packet μ ref τ t b)
  /-- Same exact law (K-mode) if not drawing the ignored phase. -/
  bare : ref = none → ∀ (b : ℕ) (θ : Θ), MeasurePreserving
    (fun z => recordWin packet μ ref τ t b (z, θ))
    ((p.law b).prod (seated packet)) (law b).toMeasure
  lim : ProbabilityMeasure bits
  weak : Tendsto law U (𝓝 lim)
  clopen (C : Set bits) : IsClopen C →
    Tendsto (fun b => (law b).toMeasure.real C) U (𝓝 (lim.toMeasure.real C))
  bit_hp (n : ℕ) : HP lim.toMeasure (loss ref τ r) (fun x => x n = true)
  freq_hp : HP lim.toMeasure (loss ref τ r) (fun x => ∃ᶠ n in atTop, x n = true)
  frequent : ∃ᶠ n in atTop, record n = true
  support : record ∈ lim.toMeasure.support
  money (s : Finset ℕ) : 0 < lim.toMeasure.real {x | ∀ n ∈ s, x n = record n}
  feasible (s : Finset ℕ) (X : ∀ b, Run K I Θ b → Prop)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ b in U, HP (joint packet μ p b) ε (X b)) :
    ∀ᶠ b in U, ∃ z, X b z ∧ ∀ n ∈ s, recordWin packet μ ref τ t b z n = record n
  realized (n : ℕ) : ∀ᶠ b in U,
    (record n = true ↔
     Win packet μ ref τ (t n) b
       (fun i => (seat i, page.oil (seat i) b)) (phase b))

/-- Quantitative admission and selection.
For joint availability with other operations we also allow
an extra event to impose, with a small fixed risk budget.
-/
structure Service (p : Press P) : Prop where
  prob (b) : IsProbabilityMeasure (joint packet μ p b)
  measurable (ref : Option I) (τ : ℝ) (t : Test K I Θ) (b : ℕ) :
    Clear packet t b → MeasurableSet {z | ranWon packet μ ref τ t b z}
  win (ref : Option I) {τ r : ℝ} {t : Test K I Θ} {b : ℕ} :
    0 < τ → Risk P packet μ t b r →
      HP (joint packet μ p b) (loss ref τ r) (ranWon packet μ ref τ t b)
  pick {U : Ultrafilter ℕ} (free : U.toFilter ≤ atTop)
    {t : ℕ → Test K I Θ} (hc : ∀ n b, Clear packet (t n) b)
    {r : ℝ} (hr : ∀ n, ∀ᶠ b in U, Risk P packet μ (t n) b r)
    {ref : Option I} {τ : ℝ} (ht : 0 < τ) (hl : loss ref τ r ≤ 1 / 2) :
    Nonempty (PrintRun P packet μ ref τ U p t r)
  bonus {U : Ultrafilter ℕ} (free : U.toFilter ≤ atTop)
    {t : ℕ → Test K I Θ} (hc : ∀ n b, Clear packet (t n) b)
    {r : ℝ} (hr : ∀ n, ∀ᶠ b in U, Risk P packet μ (t n) b r)
    {ref : Option I} {τ : ℝ} (ht : 0 < τ) (hl : loss ref τ r ≤ 1 / 2)
    {e : ℕ → Test K I Θ} {s : ℝ}
    (he : ∀ n, ∀ᶠ b in U, Risk P packet μ (e n) b s)
    (hs : (Nat.card I : ℝ) * s ≤ 1 / 8) :
    ∃ x : PrintRun P packet μ ref τ U p t r,
      ∃ᶠ n in atTop, x.record n = true ∧
        ∀ i, ∀ᶠ b in U, HP μ (1/2) (e n b i (x.seat i, x.page.oil (x.seat i) b))

/-- A high-probability guard specifically for admissibility.
Passing it (in UL) suffices to make an admissible Book, retaining
all chosen prices on a UL-set. -/
structure Backroom (p : Press P) where
  guard : ∀ b, Stockpile K b → Prop
  safe : ∀ ε : ℝ, 0 < ε → ∀ᶠ b in atTop, HP (p.law b) ε (guard b)
  file (U : Ultrafilter ℕ) (free : U.toFilter ≤ atTop) (v : ∀ b, Stockpile K b)
    (h : ∀ᶠ b in U, guard b (v b)) :
    ∃ page : Book P U,
      (∀ b, (fun σ => page.oil σ b) ∈ (p.law b).support) ∧
      (∀ᶠ b in U, ∀ σ, page.oil σ b = v b σ)

/-- Selection engine. -/
class Engine : Prop where
  available {K : Type} [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    (P : Prices K) : Nonempty (Press P)
  service {K : Type} [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    {P : Prices K} {I Θ : Type} [Finite I] [MeasurableSpace Θ]
    {packet : I → Set (K →+* ℂ)} :
    Positive packet → ∀ (μ : Measure Θ) [IsProbabilityMeasure μ] (p : Press P),
      Service P packet μ p

  backroom {K : Type} [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    {P : Prices K} (p : Press P) : Nonempty (Backroom P p)

end ExactSelection

end OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection
