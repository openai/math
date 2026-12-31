module

public import OAI.NumberTheory.Langlands.WeightMonodromy.AwayPairTheorem.AwayPair
import OAI.NumberTheory.Langlands.WDCommon
import OAI.NumberTheory.Langlands.WD.MapOps
import OAI.NumberTheory.Langlands.FRep.ArithmeticBasic
import OAI.NumberTheory.Langlands.FRep.Subrep
import OAI.NumberTheory.Langlands.FRep.OK
import OAI.NumberTheory.Langlands.FRep.TraceBasic

/-!
# AW compatible models
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open FRep

variable [LocalWDData] [AwayComparison]
variable {F : Type} [Field F] [NumberField F] {E : IntermediateField ℚ (AlgClosure ℚ)}
variable {a : TraceMember F} {β : ℝ}

private lemma roster (v : FinPlace F) (V : (b : TraceMember F) → FRep (QpBar b.p) (AbsGal F))
    (ok : ∀ b, (V b).TraceOK)
    (bound : ∀ b, a.Agrees b → (V b).ArithmeticBound b.ι E β)
    (agree : ∀ b, a.Agrees b → (V a).SameTrace a.ι (V b) b.ι) :
    ∃ M : WD (AlgClosure ℚ) (LocalWeil v.Comp), M.Rational E ∧
      ∀ b, a.Agrees b → v.p.val ≠ b.p → (M.map b.ι).Iso ((V b).wd v) := by
  by_cases h : ∃ b, a.Agrees b ∧ v.p.val ≠ b.p
  · obtain ⟨b, hb, vb⟩ := h
    have ar := (bound b hb).arithmetic
    obtain ⟨M, hm, hr⟩ := AwayComparison.rational (ok b) ar (bound b hb).traceField v vb
    refine ⟨M, hr, fun c hc vc => ?_⟩
    exact (AwayComparison.compare (ok b) (ok c) ar
      ((agree b hb).symm.trans (agree c hc)) v vb vc).transport hm
  · exact ⟨0, fun _ => WD.map_zero_iso _, fun b hb vb => (h ⟨b, hb, vb⟩).elim⟩

theorem awayPair_proof [WeightTheorem] : AwayPairTheorem := by
  intro F _ _ a E β h
  have bnd (b) (hb : a.Agrees b) : b.X.ArithmeticBound b.ι E β := h.transfer hb
  refine ⟨h.arithmetic.sameTrace, bnd, fun v =>
    ⟨roster v TraceMember.X TraceMember.ok bnd (fun _ hb => hb), fun w => ?_⟩⟩
  exact roster v (fun b => b.X.weightBlock w) (fun b => b.ok.of_embeds (embeds_sub ..))
    (fun b hb => ((WeightTheorem.weighted b.ok (bnd b hb)).bound w).arithmeticBound)
    fun b hb => WeightTheorem.blocks a.ok h b.ok hb w

end OAI.NumberTheory.Langlands.WeightMonodromy
