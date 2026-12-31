module

public import OAI.NumberTheory.Langlands.Harmonic.KernelE
public import OAI.NumberTheory.Langlands.Harmonic.Ops

/-!
# Kernel operators upstairs, componentwise
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Harmonic

open HeckeLFunctions.Kernel PTensor CompactlySupported

variable {K : Type} [Group K] [TopologicalSpace K] (H : Harmonic K)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]
    (n : ℂ)

lemma slice_actE (l : StrongDual ℂ E) (w a x) :
    leftSlice l (H.actE E n w (a ⊗πₜ[ℂ] x)) =
      n • H.squareAct (leftSlice (l.comp (feed E a)) w) x := by
  induction w using PTensor.leftInduction with
  | add _ _ h k => simp [h,k]
  | tmul A w =>
    rw [actE_tmul]
    simp [feed]

lemma diagE_eq (w) :
    H.diagE E n w = n * H.scalarChart.diag (leftSlice (tr E) w) := by
  induction w using PTensor.leftInduction with
  | add _ _ h k => simp [h,k,mul_add]
  | tmul A w =>
    rw [diagE_tmul, leftSlice_tmul, map_smul, smul_eq_mul]
    rfl

variable {E} [IsTopologicalGroup K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K]
    {H} [Nontrivial H]

lemma KernelGraphE.slice_act
    {b : TwistBy (EndC E) C_c(TimeGroup K, ℂ)} {w}
    (hw : H.KernelGraphE b w) (l : StrongDual ℂ E) (a x) :
    leftSlice l (H.actE E n w (a ⊗πₜ[ℂ] x)) =
      n • H.average (b (l.comp (feed E a))) x := by
  rw [slice_actE, (hw _).action]

end OAI.NumberTheory.Langlands.Harmonic
