module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.ArcBasic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Screening an address space

Window trials are indexed by addresses, with dates on that space.
In proofs we want to switch from addresses to evaluations with an
address. Abstract the simple integration operation.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open MeasureTheory

variable {Ω Ψ : Type} [MeasurableSpace Ω] [MeasurableSpace Ψ]

/-- A measurable address map addr : Ψ → Ω covers the space with
the correct measure (at least where the duration d is nonzero). -/
def Screen (μ : Measure Ω) (ν : Measure Ψ) (addr : Ψ → Ω) (d : Ω → ℝ) : Prop :=
  ∃ B : Set Ω, MeasurePreserving addr ν (μ.restrict B) ∧ ∀ z, z ∉ B → d z = 0

namespace Screen

variable {μ : Measure Ω} {ν : Measure Ψ} {addr : Ψ → Ω} {a d f : Ω → ℝ}

theorem all (h : MeasurePreserving addr ν μ) (d : Ω → ℝ) :
    Screen μ ν addr d :=
  ⟨Set.univ, by simpa using h, fun z hz => (hz trivial).elim⟩

variable (h : Screen μ ν addr d)
include h

theorem earlier (ha : Arc.Earlier a d) : Screen μ ν addr a := by
  obtain ⟨B,m,s⟩ := h
  exact ⟨B,m, fun z hz => le_antisymm ((ha.le z).trans (s z hz).le) (ha.nonneg z)⟩

theorem measurable : Measurable addr := by
  obtain ⟨_,m,_⟩ := h
  exact m.measurable

theorem nullPreserving : Measure.QuasiMeasurePreserving addr ν μ := by
  obtain ⟨B,m,_⟩ := h
  refine ⟨m.measurable, ?_⟩
  rw [m.map_eq]
  exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self

theorem integrable (i : Integrable f μ) : Integrable (fun z => f (addr z)) ν := by
  obtain ⟨B,m,_⟩ := h
  exact (m.integrable_comp i.restrict.aestronglyMeasurable).mpr i.restrict

theorem transfer (i : Integrable f μ) (s : ∀ z, d z = 0 → f z = 0) :
    ∫ z, f (addr z) ∂ν = ∫ z, f z ∂μ := by
  obtain ⟨B,m,b⟩ := h
  rw [← integral_map m.measurable.aemeasurable, m.map_eq]
  · exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => s z (b z hz)
  · rw [m.map_eq]; exact i.restrict.aestronglyMeasurable

theorem date (hd : Integrable d μ) : ∫ z, d (addr z) ∂ν = ∫ z, d z ∂μ :=
  h.transfer hd (fun _ => id)

end Screen
end OAI.NumberTheory.Langlands.FundamentalCurve
