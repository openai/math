module

public import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.API
public import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.Upper
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.CoreAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.Input.Leaf
import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.ControlProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermSparse

/-!
# Global-local jet law
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw

open Combinatorics.Langlands

open ArithmeticIntersections Arith

theorem proof [EvalRank] [SpCylAPI] [GermExactAPI] [HighAPI]
    [CoreAPI] [Jet.SetupAPI] [Jet.SpecializationAPI] : API where
  phase := by
    intro _ _ _ _ A _ _ _ _ _ _ _ _ _ _ _ l m p w f ph hf γ fit ha
    have hg : γ.Good := ⟨_,ph.tape.places,
      (γ.avoid_sparse ph.tape.sparse).mono fun _ h => not_not.mp h⟩
    have hc : Control γ A := control hg
    have a := ph.jetSetup.good.sample.action
    have j := ph.jetSetup.specializationLaws hf
    intro ι r x ok
    apply law_aux _ r x ok
    intro ι _ r x ok
    have reg := fun i => Input.regular a (ok i) γ
    have mod : LatExpr.Modular (fun r => fee l m.sample p w f r x) :=
      LatExpr.modular_gap_top _
    exact (((hc.modular_total f reg).mul _).unique mod
      (fun i => (Input.fee_leaf a hg j.toGenericLaws fit i (ok i)).symm)
      (total_le γ ph.toPrePhase j fit ok ha hc reg) r).symm
  control hp hs γ _ :=
    JetLaw.control ⟨_,hp,(γ.avoid_sparse hs).mono fun _ h => not_not.mp h⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw
