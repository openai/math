module

public import OAI.NumberTheory.Langlands.UFrame.NSABasic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable

/-!
# Spot evaluation

Let `U` be an ultrafilter and `μ` an indexed family of measures. Pointwise inequalities in the
limit can be tested at *spots*, ultrafilters on the total space which ignore sets of mass
tending to zero. This file defines the predicates and basic convergence API.

Intended for local laws in Paper 9.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.UFrame

open MeasureTheory Filter
open scoped Topology NNReal

variable {I : Type*} (U : UFrame I)
variable {Ω : I → Type*} [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i))

/-- Sets of asymptotically full measure. -/
def tail : Filter (Sigma Ω) where
  sets := {s | Tendsto (fun i => μ i {x | (⟨i, x⟩ : Sigma Ω) ∉ s}) U.f (𝓝 0)}
  univ_sets := by simp
  sets_of_superset := by
    intro s t hs h
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
    · exact fun _ => zero_le
    · exact fun _ => measure_mono (fun _ => mt (@h _))
  inter_sets := by
    intro s t hs ht
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using Tendsto.add hs ht)
    · exact fun _ => zero_le
    · intro i
      simp only [Set.mem_inter_iff, not_and_or, Set.ofPred_or]
      exact measure_union_le _ _

def Spot := {v : Ultrafilter (Sigma Ω) // (v : Filter _) ≤ U.tail μ}

variable {E : Type*} [TopologicalSpace E]

/-- Eventual uniform bound on mass. -/
def Thick : Prop := ∃ C : ℝ≥0, ∀ᶠ i in U.f, μ i Set.univ ≤ C

/-- Uniformly bounded measurable field. Precompact, no measurable space required for target. -/
structure Tame (g : ∀ i, Ω i → E) : Prop where
  compact : ∃ K : Set E, IsCompact K ∧ ∀ᶠ i in U.f, ∀ᵐ x ∂μ i, g i x ∈ K
  meas : ∀ᶠ i in U.f, AEStronglyMeasurable (g i) (μ i)

variable {U μ}

theorem eventually_tail {P : Sigma Ω → Prop} :
    (∀ᶠ z in U.tail μ, P z) ↔ Tendsto (fun i => μ i {x | ¬ P ⟨i, x⟩}) U.f (𝓝 0) :=
  Iff.rfl

theorem eventually_tail_of_ae {P : Sigma Ω → Prop}
    (h : ∀ᶠ i in U.f, ∀ᵐ x ∂μ i, P ⟨i, x⟩) : ∀ᶠ z in U.tail μ, P z :=
  tendsto_const_nhds.congr' (EventuallyEq.symm h)

theorem tendsto_tail : Tendsto Sigma.fst (U.tail μ) U.f := by
  intro s hs
  apply eventually_tail_of_ae
  filter_upwards [hs] with i hi using Eventually.of_forall fun _ => hi

namespace Spot

abbrev u (w : U.Spot μ) : UFrame (Sigma Ω) := ⟨w.1⟩
abbrev f (w : U.Spot μ) : Filter (Sigma Ω) := w.u.f

theorem le_tail (w : U.Spot μ) : w.f ≤ U.tail μ := w.2

theorem fst (w : U.Spot μ) : Tendsto Sigma.fst w.f U.f :=
  tendsto_tail.mono_left w.2

end Spot

theorem tail_iff_spot {P : Sigma Ω → Prop} :
    (∀ᶠ z in U.tail μ, P z) ↔ ∀ w : U.Spot μ, ∀ᶠ z in w.f, P z :=
  ⟨fun h w => w.2 h, fun h => mem_iff_ultrafilter.mpr fun v hv => h ⟨v, hv⟩⟩

theorem Spot.of_ae (w : U.Spot μ) {P : Sigma Ω → Prop}
    (h : ∀ᶠ i in U.f, ∀ᵐ x ∂μ i, P ⟨i, x⟩) : ∀ᶠ z in w.f, P z :=
  w.2 (eventually_tail_of_ae h)

def Spot.eval [Nonempty E] (w : U.Spot μ) (g : ∀ i, Ω i → E) : E :=
  limUnder w.f (fun z => g z.1 z.2)

theorem Spot.eval_eq [T2Space E] [Nonempty E] (w : U.Spot μ) {g : ∀ i, Ω i → E} {x : E}
    (hg : Tendsto (fun z : Sigma Ω => g z.1 z.2) w.f (𝓝 x)) : w.eval g = x :=
  hg.limUnder_eq

theorem Tame.tendsto [T2Space E] [Nonempty E] {g : ∀ i, Ω i → E}
    (hg : U.Tame μ g) (w : U.Spot μ) :
    Tendsto (fun z : Sigma Ω => g z.1 z.2) w.f (𝓝 (w.eval g)) := by
  obtain ⟨K, hK, hk⟩ := hg.compact
  obtain ⟨x, -, hx⟩ := hK.ultrafilter_le_nhds' (w.1.map (fun z : Sigma Ω => g z.1 z.2)) (w.of_ae hk)
  rw [w.eval_eq (x := x) hx]
  exact hx

end OAI.NumberTheory.Langlands.UFrame
