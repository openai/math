module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Reflection
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.PerturbationLimit

/-! # General activation estimates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena MeasureTheory Filter
open scoped unitInterval NNReal Topology

variable [Digit]

open StateSpace

theorem radiance [Arena.Facts] [StateLaws] [StepMotion] [ShearOne] : LocalPriceLaws where
  bounds := radius
  frame_one := frame_one
  uniform := uniform_glow real_lens
  uniformC := uniform_glow duo_lens
  applies s t := {
    real h := by
      have sh := shines s.season.realRound h s real_lens
      exact ⟨sh, fun _ => realMaxwell_isMaxwell _, sh.1.tingling s.season⟩
    complex h := by
      have sh := shines (s.season.duoRound _) h s duo_lens
      refine ⟨sh, fun _ => complexMaxwell_isMaxwell _, fun _ => Maxwell.conj (complexMaxwell_isMaxwell _), ?_⟩
      rw [← mirror]
      have w := sh.2 {conjMatrix Unit} isCompact_singleton (by simp [abs_det_conjMatrix])
      exact w.pass (fun _ _ => conjMatrix Unit) (.of_forall fun _ => rfl) }

omit [Digit] in
theorem Glow.of_prerequisites [Arena.Facts] [StateLaws] [StepMotion] [ShearOne] :
    Glow :=
  fun [_] => radiance

end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
