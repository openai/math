module

public import OAI.NumberTheory.Langlands.Meter.Basic
public import OAI.NumberTheory.Langlands.IndepPair
public import Mathlib.MeasureTheory.Function.SimpleFunc

/-!
# Tagged cuts

See P2 fc:lev:tag. `m.tag P x` is the tag of the family of cuts `x : S → β` by `m`,
where `P` is the independent pair (allowing tensoring cuts).
Formally, take the closure of (simple function, its tag), using AE sequential
convergence in rank distance.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.Meter

variable {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α]
  {β : Type*} [Lattice β] [BoundedOrder β] [Ranked β]
  {γ : Type*} [Lattice γ] [BoundedOrder γ] [Ranked γ]
  {S : Type*} [MeasurableSpace S]
  (m : Meter α S) (P : IndepPair α β γ)

open Topology Filter

/-- Tag a simple family of cuts. -/
def simpleTag (x : SimpleFunc S β) : γ :=
  x.range.sup fun b ↦ P.rect (m.cell (x ⁻¹' {b})) b

/-- Tag relation. -/
def IsTag (x : S → β) (y : γ) : Prop :=
  letI := Ranked.metricSpace β
  letI := Ranked.metricSpace γ
  ∃ f : ℕ → SimpleFunc S β,
    (∀ᵐ s ∂m.measure, Tendsto (fun n ↦ f n s) atTop (𝓝 (x s))) ∧
    Tendsto (fun n ↦ m.simpleTag P (f n)) atTop (𝓝 y)

/-- Tag a family of cuts. Specified on AEStronglyMeasurable families, when the output
lattice is complete and all lattices normalized. -/
def tag (x : S → β) : γ := Classical.epsilon (m.IsTag P x)

theorem isTag_simpleTag (x : SimpleFunc S β) : m.IsTag P x (m.simpleTag P x) := by
  let := Ranked.metricSpace β
  let := Ranked.metricSpace γ
  exact ⟨fun _ ↦ x, Eventually.of_forall fun _ ↦ tendsto_const_nhds, tendsto_const_nhds⟩

end OAI.NumberTheory.Langlands.Meter
