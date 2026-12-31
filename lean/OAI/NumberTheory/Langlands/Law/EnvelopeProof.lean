module

public import OAI.NumberTheory.Langlands.LawEnvelope
public import OAI.NumberTheory.Langlands.LawModel
public import OAI.NumberTheory.Langlands.GenerationAPI
public import OAI.NumberTheory.Langlands.RankAPI
public import OAI.NumberTheory.Langlands.Law.Calc
import OAI.NumberTheory.Langlands.AF.Generates.ActMeasured
import OAI.NumberTheory.Langlands.ActionA.InternalBasic
import OAI.NumberTheory.Langlands.AF.RankGenerates.RealizableGen
import OAI.NumberTheory.Langlands.Law.Multiply
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.AI.AIRank
import OAI.NumberTheory.Langlands.BiAF.BiPre

/-! Proof of the module envelope API. -/

public section

namespace OAI.NumberTheory.Langlands.Law

open ActionA

variable [Calc]
  {C D A K : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
  [Tensor K] [Abel K] [Measured K] [TensorMeasured K]

/-- Rank formula in any category model; no module functor structure yet. -/
private theorem formula {S : ActionA C A} {L : TLaw C A} (h : Compatible S L)
    [Abel D] [Measured D] {i : AF C D}
    (hi : ∀ ⦃X Y⦄ (f : Mor X Y), (len D).rk (i.map f) = L.rk f) :
    S.RankFormula i := by
  intro X Y a b f g
  rw [hi, hi, h.rk_map]

private theorem measured [Abel C] [Measured C] {S : ActionA C A}
    (h : S.IsRealizable) : S.IsMeasured :=
  rankFormula_id.mp (formula h.compatible (fun _ _ f => (S.law_rk f).symm))

variable [RankGenerationAPI] [ModelAPI]

private theorem finish [Abel D] [Measured D]
    {S : ActionA C A} {L : TLaw C A} (h : Compatible S L) {T : ActionA D A}
    (k : S.ModFun T) (hk : k.toAF.Generates) (hT : T.toBiAF.RightScaling)
    (hr : ∀ ⦃X Y⦄ (f : Mor X Y), (len D).rk (k.map f) = L.rk f) :
    IsEnvelope L k := by
  have pull := k.pull_law_of_balanced h.balanced hr
  have h' : Realizable (T.law.pull k.toAF) := by rw [pull]; exact h.realizable
  have real : T.IsRealizable := (hk.rankGenerates.realizable_iff hT).mpr h'
  refine ⟨hk, measured real, real, pull, @hr, fun X => ?_⟩
  rw [← pull, TLaw.pull_mass, law_mass]

variable [GenerationAPI]

theorem haveEnvelopeAPI : EnvelopeAPI where
  measured := measured
  mk_envelope {C A K} _ _ _ _ _ _ _ _ {S j L} h hj := by
    obtain ⟨B, _, _, _, _, _, q, F, -, -, hF⟩ := h.realizable.model
    obtain ⟨D, _, _, i, d, hi, hd, ⟨e⟩⟩ := GenerationAPI.factor F
    have link ⦃X Y⦄ (f : Mor X Y) : (len D).rk (i.map f) = L.rk f := by
      rw [← hd.rk_eq, ← i.seq_map, e.rk_eq, hF, observe_rk]
    obtain ⟨T, k, rfl, hT, hcoh⟩ := hi.lift_action ((formula h link).of_restrict hj)
    have scale : (T.restrict j).toBiAF.RightScaling := by
      change (T.pre (AF.id D) j.toAF).RightScaling
      intro a
      rw [BiAF.pre_right]
      exact ⟨_, hT (j a)⟩
    have ok := finish h (k.restrict j) hi scale link
    exact ⟨D, _, _, T, k, ok, ok.measured.of_restrict hj, hcoh⟩

end OAI.NumberTheory.Langlands.Law
