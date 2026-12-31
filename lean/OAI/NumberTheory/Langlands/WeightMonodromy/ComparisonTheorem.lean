module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ComparisonStatement
public import OAI.NumberTheory.Langlands.ComparisonLabelBasic
public import OAI.NumberTheory.Langlands.ComparisonAPI
import OAI.NumberTheory.Langlands.FRep.ArithmeticBasic
import OAI.NumberTheory.Langlands.FRep.TraceBasic
import OAI.NumberTheory.Langlands.WDCommon
import OAI.NumberTheory.Langlands.FRep.GlobalRes

/-!
# Deriving Theorem B
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open Langlands

open Langlands.FRep _root_.Filter

variable [PeriodRings]

/-- Comparison clause of labelled recovery. -/
@[expose] def LabelComparison : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)} (_ : X.Geometric)
    {p' : ℕ} [Fact p'.Prime] {Y : FRep (QpBar p') (AbsGal F)} (_ : Y.Geometric)
    {ι : AlgClosure ℚ →+* QpBar p} {ι' : AlgClosure ℚ →+* QpBar p'},
    (∀ᶠ v in degreeOne F, SameRoots ι ι' (X.aFrobRoots v) (Y.aFrobRoots v)) →
    ∀ τ : F →+* AlgClosure ℚ, X.ht (ι.comp τ) = Y.ht (ι'.comp τ)

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]

private lemma sum_ht (X : FRep (QpBar p) (AbsGal F)) (ι : AlgClosure ℚ →+* QpBar p) :
    ∑ τ, ((X.ht τ).sum : ℚ) = ∑ τ, ((X.ht (ι.comp τ)).sum : ℚ) := by
  symm
  refine Fintype.sum_bijective (fun τ => ι.comp τ) ?_ _ _ (fun _ => rfl)
  exact (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ h => RingHom.ext fun x => ι.injective (DFunLike.congr_fun h x),
     by rw [NumberField.Embeddings.card, NumberField.Embeddings.card]⟩

theorem theoremB [LocalWDData] [LabelTheorem] [ArithmeticDual] [ArithmeticCriterion]
    [ExactComparison] [UniformModels] (full : FullImpl) (lab : LabelComparison) :
    ExactLocalCompatibility where
  criterion a := ArithmeticCriterion.equiv a.ok _
  main := by
    intro F _ _ a ha
    obtain ⟨E, fd, field⟩ := UniformModels.field a.ι ha a.ok.semisimple
    have ar := GeometricArithmetic.arithmetic ha a.ok.semisimple a.ι
    have self : a.Agrees a := ar.sameTrace
    have ar' {b : TraceMember F} (hb : a.Agrees b) := ar.transfer hb
    have geom {b : TraceMember F} (hb : a.Agrees b) :=
      ArithmeticCriterion.geometric b.ok (ar' hb)
    have mat {b c : TraceMember F} (hb : a.Agrees b) (hc : a.Agrees c)
        {K : Type} [Field K] [NumberField K] (f : ClosureHom F K) : b.Match c f := by
      unfold TraceMember.Agrees at hb hc
      exact TraceMember.Agrees.toMatch (hb.symm.trans hc) full (ar' hb) f
    have lbl {b : TraceMember F} (hb : a.Agrees b)
        {K : Type} [Field K] [NumberField K] (f : ClosureHom F K) {V}
        (hv : b.Label f V) : V.Geometric ∧ V.Semisimple ∧ V.SameTrace b.ι V b.ι := by
      have ok := hv.ok (ar' hb)
      have av := hv.arithmetic (ar' hb)
      exact ⟨ArithmeticCriterion.geometric ok av, ok.semisimple, av.sameTrace⟩
    refine ⟨E, fd, self, @geom, @mat, @lbl, ?_, ?_, ?_⟩
    · intro b c hb hc K _ _ f V W hv hw ht
      have m := (mat hb hc f).with_tate
      have hl := lab (lbl hb f hv).1 (lbl hc f hw).1 (m.roots hv hw ht).degreeOne
      refine ⟨hl, ?_⟩
      rw [arithWeight, arithWeight, m.dim hv hw ht, sum_ht V b.ι, sum_ht W c.ι]
      simp_rw [hl]
    · intro v
      have hgen : a.Label (.id F) a.X := by
        unfold TraceMember.Label
        rw [galRes_id]
        exact a.X.withTate_self
      obtain ⟨M, hm⟩ := field _ hgen v
      exact ⟨M, fun {b} hb => (ExactComparison.compare ha a.ok.semisimple (geom hb)
        b.ok.semisimple hb v).transport_field hm⟩
    · intro b hb K _ _ f V hv v
      obtain ⟨U, hu, tuv⟩ := (mat self hb f).with_tate.back hv
      obtain ⟨M, hm⟩ := field _ hu v
      obtain ⟨gu, su, -⟩ := lbl self f hu
      obtain ⟨gv, sv, -⟩ := lbl hb f hv
      have hv' := (ExactComparison.compare gu su gv sv tuv v).transport_field hm
      refine ⟨M, hv', ?_⟩
      intro c hc W hw tvw
      obtain ⟨gw, sw, -⟩ := lbl hc f hw
      exact (ExactComparison.compare gv sv gw sw tvw v).transport_field hv'

end OAI.NumberTheory.Langlands.WeightMonodromy
