module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.API
public import OAI.NumberTheory.Langlands.FundamentalCurve.Hem.StrandAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Hem.Postmark
import OAI.NumberTheory.Langlands.FundamentalCurve.Hem.Finish
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.EscapeArtin
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSpectrum
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCompact.Compact
import OAI.NumberTheory.Langlands.FundamentalCurve.CompletionClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RegularResolutionAPI.RegularClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ResolutionAPI.DryClosure
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.RankQuotClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChamberClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileTrace
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Watch.RangeAPI.RangeProof

/-! P2 axes:endpoints. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Hem

open ArithmeticIntersections Arith Strand

attribute [local instance]
  HaveSpectrum.proved HaveCompact.proved TowerRegularAPI.proved RegularResolutionAPI.proved
  ResolutionAPI.proved_false EvalRank.proved ChamberGrade.proved TraceKit.proved
  HaveCanSpec.proved Watch.RangeAPI.proved

public theorem endpoints {B : Base} [B.R.NeutralTensor] [B.Valid] {T : Tower B} [T.Valid]
    {L : T.Level} (D : Venue L) (ok : D.Laws)
    {C : Ac.{0}} {V : C → Type} {J : Type} [Finite J] {X : C}
    (F : AF C L.H.B) (t : PPTrial V J X) :
    Nonempty (Reply D F t) := by
  have : L.H.IsDense := (L.regular.horiz_good false (by simp)).dense
  refine finish D F t ?_ ok.toEndpoints ok.toTrialLaws
  intro x
  by_cases g : x.IsGeneric
  · rw [Point.isGeneric_iff.mp g]
    obtain ⟨f, h⟩ := L.exists_escape_seq
    exact mem_closure_of_tendsto h (Filter.Eventually.of_forall fun i => ⟨(f i).pt, rfl⟩)
  · exact subset_closure ⟨⟨x, g⟩, rfl⟩

public theorem issued {B : Base} [B.R.NeutralTensor] [B.Valid] {T : Tower B} [T.Valid]
    {L : T.Level} (x : L.Pt) : Issued x := by
  have : L.H.IsDense := (L.regular.horiz_good false (by simp)).dense
  exact issue x

end OAI.NumberTheory.Langlands.FundamentalCurve.Hem
