module

public import OAI.NumberTheory.Transcendence.Exponential.LogScaled
public import OAI.NumberTheory.Transcendence.Exponential.Headline
public import OAI.NumberTheory.Transcendence.Exponential.Numerical.OverLog
import OAI.NumberTheory.Transcendence.Arith.Scale.Quotient
import OAI.NumberTheory.Transcendence.Fields.Core

/-! Ordinary independence from scaled independence. -/

public section

namespace OAI.NumberTheory.Transcendence.Exponential

open Arith


open IntermediateField

theorem LogAI.assemblyStep.{u} (h : LogAIScaled.{u}) : LogAI.{u} := by
  intro ι ℓ hℓ li
  obtain ⟨σ⟩ := (inferInstance : Nonempty Scale)
  exact (ai_bot.mp ((h ι ℓ hℓ li σ).mono_base bot_le)).of_comp σ.ι

theorem ExpOverLog.assemblyStep (h : ExpOverLogScaled) : ExpOverLog := by
  intro β hβ hh
  obtain ⟨σ⟩ := (inferInstance : Nonempty Scale)
  rw [← mem_acl, ← map_mem_acl σ.ι, mem_acl] at hh
  exact h β hβ σ (hh.mono_base le_sup_right)

end OAI.NumberTheory.Transcendence.Exponential
