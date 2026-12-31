module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.MillAmp
public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowTransition
public import OAI.NumberTheory.Langlands.FundamentalCurve.SourceAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.FullSampleBasic
import OAI.NumberTheory.Langlands.Profile.Translate
import OAI.NumberTheory.Langlands.FundamentalCurve.Stability
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Mill shifts at all stages
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open Level
open scoped Ac

variable {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
  [SecondCountableTopology T.K] [LevelSourceAPI]
  {L : T.Level} {q : LieQuotient T.K}

namespace Mill

theorem core_act (m : Mill q) (h : lie q ≤ L) (A : Profile q.G) :
    L.sample.Core (B.R.ofNG m.wire) (m.kernel A) ∧
      ∀ z : L.Z, L.sample.act (B.R.ofNG m.wire) z (m.kernel A) =
        m.kernel (A.right (TimeGroup.map (projOfLE h) z)) := by
  obtain ⟨core, act⟩ := LevelSourceAPI.core_ker m.works m.hw A
  unfold kernel
  simp only [Sb.tensor_top]
  have c := sample_core_mono h core
  have n : (B.R.ofNG m.V).Neutral := m.V.property
  refine ⟨L.sample_action.core_tRight c n, fun z => ?_⟩
  refine (L.sample_action.act_tRight c n z).trans ?_
  exact congrArg ((tRight _).sub) ((sample_act_projOfLE h core z).symm.trans (act _))

theorem eval_kernel (m : Mill q) (h : lie q ≤ L) (A : Profile q.G) (z : L.Z) :
    L.D.eval z (X := (show B.R.N from m.wire)) (m.kernel A) =
      m.kernel (A.right (TimeGroup.map (projOfLE h) z)) :=
  (L.eval_eq_act ..).trans ((m.core_act h A).2 z)

end Mill

namespace Level

theorem millShift [T.WireTransition] [L.wires.Laws] : L.MillShift := by
  intro q m A C X Y i p h x y
  refine ⟨h.below,
    ⟨?_, h.into.firm.tr y, ?_⟩,
    ⟨?_, h.onto.firm.tr x, ?_⟩⟩
  · rw [Profile.mass_right]; exact h.into.fits
  · refine (L.arrowTr_range h.into.firm.strict.rat y).trans ?_
    rw [h.into.image]
    exact m.eval_kernel h.below C y
  · rw [Profile.mass_right]; exact h.onto.fits
  · refine (L.arrowTr_ker h.onto.firm.strict.rat x).trans ?_
    rw [h.onto.ker]
    exact m.eval_kernel h.below A x
