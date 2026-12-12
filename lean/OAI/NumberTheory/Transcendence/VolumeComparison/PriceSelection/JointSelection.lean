module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection.LocalPrices
public import OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection.SamplingCondition
public import OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison.Inequality

/-!
# Selection for simultaneous tickets

Assembly interface (solution side only). For *Arithmetic estimates* §H and §13.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection

open PeriodBounds ExactCosts Filter MeasureTheory
open scoped EmbeddingLaw OAI.Analysis.Harmonic

variable {K : Type} [Field K] [NumberField K] {Pkt : Type}

/-- Packet-data uses the specified price laws. -/
def PD.Fits (D : PD K Pkt) (P : Prices K) : Prop :=
  ∀ b σ, (D.sheet b).law none (D.sheet b).arch σ =
    (P.portion _ (tick_pos b)).law σ

section

variable [FieldComparison.CentroidCosts] (P : Prices K) (U : Ultrafilter ℕ) (free : U.toFilter ≤ atTop)
    (packet : Pkt → Set (K →+* ℂ)) (δ : ℝ) (pos : 0 < δ)
    (mass : ∀ i, δ ≤ (sky K none).real (packet i))

abbrev PD.mint : PD K Pkt :=
  ⟨{none}, FieldComparison.vent P, U, free, packet, δ, pos, mass⟩

lemma PD.mint_fits : (PD.mint P U free packet δ pos mass).Fits P := fun _ _ => rfl

end

structure Ink (D : PD K Pkt) (P : Prices K) (Θ : Type) where
  book : Book P D.U
  seat : Pkt → (K →+* ℂ)
  mem (i) : seat i ∈ D.packet i
  phase : ℕ → Θ

namespace Ink

variable {D : PD K Pkt} {P : Prices K} {Θ : Type} (I : Ink D P Θ)

abbrev draw (i : Pkt) : Draw D where
  i := i
  σ := I.seat i
  mem := I.mem i
  price := I.book.oil (I.seat i)

variable [MeasurableSpace Θ]

/-- Across all packets, success at shared phase, plus high probability over phases. -/
structure Good (μ : Measure Θ) (τ : ℝ) (t : Ticket D Θ) : Prop where
  stamped (i) : t.Stamped (I.draw i) I.phase
  cleared (i) : t.Cleared μ (I.draw i) τ

variable {I} {μ : Measure Θ} {τ τ' : ℝ} {s t : Ticket D Θ}

lemma Good.weaken (h : I.Good μ τ t) (hle : τ ≤ τ') : I.Good μ τ' t :=
  ⟨h.stamped, fun i => (h.cleared i).weaken hle⟩

lemma Good.mono [IsFiniteMeasure μ] (h : I.Good μ τ s) (hle : s ≤ t) : I.Good μ τ t :=
  ⟨fun i => (h.stamped i).mono hle, fun i => (h.cleared i).mono hle⟩

end Ink

def printShare (Pkt : Type) : ℝ := 1 / (8 * (Nat.card Pkt + 1 : ℝ))

lemma printShare_pos (Pkt : Type) : 0 < printShare Pkt := by
  unfold printShare
  positivity

def printLimit (Pkt : Type) (τ : ℝ) : ℝ :=
  min τ (printShare Pkt) * printShare Pkt / 2

lemma printLimit_pos (Pkt : Type) {τ : ℝ} (h : 0 < τ) : 0 < printLimit Pkt τ := by
  have := printShare_pos Pkt
  unfold printLimit
  positivity

/-- Select, for cofinally many requests, a common Ink realizing a
ticket for each (assembly node). A request can include auxiliary witnesses. -/
class JointSelection : Prop where
  pick {K : Type} [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    {Pkt : Type} [Finite Pkt] {D : PD K Pkt} {P : Prices K} (fit : D.Fits P)
    {τ : ℝ} (ht : 0 < τ)
    {Θ : Type} [MeasurableSpace Θ] {μ : Measure Θ} [IsProbabilityMeasure μ]
    {R : ℕ → Ticket D Θ → Prop}
    (h : ∃ᶠ n in atTop, ∃ t, R n t ∧ t.Printed μ (printLimit Pkt τ)) :
    ∃ I : Ink D P Θ, ∃ᶠ n in atTop, ∃ t, R n t ∧ I.Good μ τ t

end OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection
