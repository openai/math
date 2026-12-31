module

public import OAI.NumberTheory.Langlands.FundamentalCurve.RunnerAPI.RenewalRunnerAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalRunnerMorphAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Rates
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExistAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalMPAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.RunnerMorph.RunnerBack
import OAI.NumberTheory.Langlands.RunnerMorphOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Along
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SmallLimit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Coherent

/-! # Runners for passage and return -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith ED
open Cardinal

section

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ} {I : Type} {U : UFrame I}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}

private theorem back [EvalMPAPI]
    (h : l.RunSetup m) (hs : s.Valid)
    {T W : Arith} {j : Map T W} {a : ALim U (fun _ => R) j}
    {f : Map R T} (diag : Diagonal a.pass f) {θ} (large : 𝔠 < θ)
    (ret : ReturnFilter f θ) (reg : R.Reg) :
    ∀ᶠ r in ret.l,
      ScalarRunner (a.passAlong r.toMap r.strong reg) (f.seq r.toMap) l m s l m s := by
  have := h.arith
  have := h.trimmed
  have := h.form
  exact (RunnerMorph.back_self h.toUnitPhase hs diag.strong large ret).mono
    (fun r b => b.runner (diag.passAlong r.toMap r.strong reg))

private theorem back_ec [LimitsAPI] [DiagonalAPI] [EvalMPAPI]
    (h : l.RunSetup m) (hs : s.Valid)
    {Λ} (ec : R.EC Λ) [U.CI] (size : #I < Λ.ord.cof) :
    ∃ (p : Passage U (fun _ => R) R) (f : Map R R),
      ScalarRunner p f l m s l m s := by
  have := h.arith
  obtain ⟨_,_,_,_,_,_,_,_,⟨d⟩,⟨ret⟩⟩ := ec.smallLimit U size
  obtain ⟨_,runner⟩ := (back h hs d ec.large.cof_gt ret (reg_of_coherent R)).exists
  exact ⟨_,_,runner⟩

end

public theorem RunnerAPI.of_transport
    [RunnerMorphAPI] [LimitsAPI] [DiagonalAPI] [EvalMPAPI] [SetupPricesAPI] [RatesAPI] :
    RunnerAPI where
  forward h hs := by
    intro _ _ _ _ _ _ diag
    have := h.arith
    have := h.trimmed
    have := h.form
    obtain ⟨_,_,_,_,_,g⟩ := RunnerMorphAPI.forward h.toUnitPhase hs diag.strong
    exact ⟨_,_,_,_,_,g.runner diag⟩
  back h hs := _root_.OAI.NumberTheory.Langlands.FundamentalCurve.back h hs
  ec h hs := back_ec h hs
  compat h := ⟨h.rates.slotOK, h.rates.regularLSC, fun _ hf => h.rates.cost hf.eligible⟩

end OAI.NumberTheory.Langlands.FundamentalCurve
