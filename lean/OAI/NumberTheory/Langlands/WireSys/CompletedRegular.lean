module

public import OAI.NumberTheory.Langlands.WireSys.Sub.CompleteLift
public import OAI.NumberTheory.Langlands.ResolutionRegular
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReflectionAPI
import OAI.NumberTheory.Langlands.WireSys.ArithModel.Resolution.Benefits

/-!
# Regularity after completion

Over a regular horizontal system any describing model gets the
regular benefits, including a realization over the completed ambient.
-/

public section

namespace OAI.NumberTheory.Langlands.WireSys

open ArithmeticIntersections Arith

namespace ArithModel

theorem Regular.completion [CompletionPersistenceAPI]
    {C : Ac.{0}} [Tensor C] {S : WireSys C} {M : S.ArithModel}
    (h : M.Regular) {P : M.R.FormCompletion} (w : P.Valid) :
    (M.completeModel P).Regular where
  coherent := letI := h.coherent; w.coherent
  complete := h.complete
  dense X := by
    simp only [completeModel_d w]
    exact h.dense X
  optimized := by
    intro X J x
    have t : (M.completeModel P).tiltSup J x = M.tiltSup J x := by
      simp only [tiltSup, completeModel_d w]
    rw [t, ← h.optimized]
    have e := w.strong (M.bundle X) (J.map fun p => (p.1, M.cut p.2)) x
    simpa only [List.map_map, Function.comp_def, P.incl_sub, completeModel_cut] using! e

end ArithModel

namespace Sub.Describes

variable {c : Bool} [BasedLiftAPI c] [BasedTestAPI] [RegularResolutionAPI]
  [FormCompletionAPI]

theorem good_completed {R : Arith} [R.NeutralTensor]
    {U : R.wires.Sub} {H : U.sys.ArithModel} (v : U.Describes c H) (h : U.Regular)
    {P : R.FormCompletion} (w : P.Valid) :
    ∃ m, ArithModel.Resolution.Good (M := U.arithModel.completeModel P) ⟨H, m⟩ c :=
  (v.realizes_completed w).imp (fun _ => (h.completion w).good)

theorem properties [ReflectionAPI] {R : Arith} [R.Compatible]
    {U : R.wires.Sub} {H : U.sys.ArithModel} (v : U.Describes c H) (h : U.Regular) :
    H.R.Compatible ∧ H.R.Trimmed ∧ H.R.IsDense := by
  have w := HaveFormCompletion.valid R
  have : (U.arithModel.completeModel R.formCompletion).R.Compatible := w.compatible
  obtain ⟨_, t⟩ := v.good_completed h w
  exact ⟨t.compatible, t.trimmed, t.dense⟩

end Sub.Describes
end OAI.NumberTheory.Langlands.WireSys
