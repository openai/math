module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FieldOver.Classical
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Towers of parameter values

A technical property of the classical field, to allow working compatibly
through a tower of parameters with polynomial substitutions. Loosely,
the first parameter is a good generator of the field up to taking the
completion of the algebraic closure. Not every parameter in the field,
even in a standard classical field, should be assumed to be this good!
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.FieldOver

open Polynomial Filter

variable {G : Ground} (F : FieldOver G)

/-- Tower of parameters. -/
structure Spring where
  t : ℕ → unitBall F.K
  den : ℕ → ℕ+
  nonzero (i) : t i ≠ 0
  small (i) : ‖t i‖ < 1
  depth (i) : -Real.log ‖t i‖ = Real.log G.p / (den i : ℕ)
  many (d : ℕ+) : ∀ᶠ i in atTop, d ∣ den i
  step (i) : ∃ f : G.k[X], t i = aeval (t (i + 1)) f
  approx (x : unitBall F.K) (ε : ℝ) (h : 0 < ε) :
    ∃ i, ∃ f : G.k[X], ‖x - aeval (t i) f‖ < ε

/-- Compatible wild planning is possible starting at a chosen scale. -/
def Temperate : Prop :=
  ∀ d : ℕ+, ∃ s : F.Spring, s.den 0 = d ∧ (s.t 0 : F.K) = F.scale (((d:ℕ):ℚ)⁻¹)


namespace Spring

variable {F} (s : F.Spring)

lemma reaches {i j} (h : i ≤ j) : ∃ f : G.k[X], s.t i = aeval (s.t j) f := by
  induction h with
  | refl => exact ⟨X, by simp⟩
  | @step j _ ih =>
    obtain ⟨f,hf⟩ := ih
    obtain ⟨g,hg⟩ := s.step j
    exact ⟨f.comp g, by rw [hf, hg, aeval_comp]⟩

lemma eventually (x : unitBall F.K) {ε : ℝ} (h : 0 < ε) :
    ∀ᶠ j in atTop, ∃ f : G.k[X], ‖x - aeval (s.t j) f‖ < ε := by
  obtain ⟨i,f,hf⟩ := s.approx x ε h
  filter_upwards [eventually_ge_atTop i] with j hj
  obtain ⟨g,hg⟩ := s.reaches hj
  exact ⟨f.comp g, by rwa [aeval_comp, ← hg]⟩

include s in
lemma classical : F.Classical := by
  intro a ε h
  have h : ∀ᶠ j in atTop, ∀ x ∈ a, ∃ f : G.k[X], ‖x - aeval (s.t j) f‖ < ε := by
    rw [eventually_all_finset]
    exact fun x _ => s.eventually x h
  obtain ⟨i,hi⟩ := h.exists
  exact ⟨s.t i,s.nonzero i,s.small i,hi⟩

end Spring

lemma Temperate.classical {F : FieldOver G} (h : F.Temperate) : F.Classical :=
  (h 1).choose.classical

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.FieldOver
