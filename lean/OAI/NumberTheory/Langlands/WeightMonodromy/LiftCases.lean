module

public import OAI.NumberTheory.Langlands.FRep.Pieces
public import OAI.NumberTheory.Langlands.FRep.ArithmeticMatch
import OAI.NumberTheory.Langlands.FRep.ArithmeticBasic
import OAI.NumberTheory.Langlands.FRep.Tate
import OAI.NumberTheory.Langlands.RootBound
import OAI.NumberTheory.Langlands.FRep.OK
import OAI.NumberTheory.Langlands.WDTate
import OAI.NumberTheory.Langlands.FRep.FRepSimple

/-!
# Reducing comparison to simple normalized cases
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open FRep

variable [LocalWDData]
variable {F : Type} [Field F] [NumberField F]
variable {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime]
variable (v : FinPlace F)
variable (P : FRep (QpBar p) (AbsGal F) → Prop) (Q : FRep (QpBar p') (AbsGal F) → Prop)

/-- WD respects sums and twists on a class (will be trace OK and,
in coefficient characteristics, geometric). -/
structure EvalArena : Prop where
  ok {X} : P X → X.TraceOK
  sums {X} : P X → X.WDSums v
  sub {X A} : P X → Embeds A X → P A
  tate {X} : P X → ∀ d, P (X.tate d)
  tate_wd {X} : P X → ∀ d, ((X.tate d).wd v).Iso ((X.wd v).tate d)

variable {v P Q}
variable {X : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p}
variable {Y : FRep (QpBar p') (AbsGal F)} {ι' : AlgClosure ℚ →+* QpBar p'}

lemma lift_cases [LabelTheorem]
    (a : EvalArena v P) (b : EvalArena v Q)
    (cases : ∀ {A B}, P A → Q B → A.Simple → B.Simple →
      ∀ {E β}, A.IntegralBound ι E β → B.IntegralBound ι' E β →
        A.SameTrace ι B ι' → SameWD ι ι' (A.wd v) (B.wd v))
    (hx : P X) (hy : Q Y)
    (ar : X.Arithmetic ι) (ht : X.SameTrace ι Y ι') :
    SameWD ι ι' (X.wd v) (Y.wd v) := by
  refine (ar.tensorMatch (a.ok hx) (b.ok hy) ht).sameWD (a.sums hx) (b.sums hy) ?_
  intro A B ax by' sa sb tab
  have pa := a.sub hx ax
  have qb := b.sub hy by'
  have sub := ar.of_subquotient (a.ok hx) ax.isSubquotient
  obtain ⟨d, E, β, h⟩ := (sub.eventually_recognized (a.ok pa)).exists
  have i := h.integralBound (a.ok (a.tate pa d)).2
  have m := cases (a.tate pa d) (b.tate qb d) (sa.twist _) (sb.twist _)
    i (i.transfer (tab.tate d)) (tab.tate d)
  have m := m.congr (a.tate_wd pa d) (b.tate_wd qb d)
  simpa using m.tate (-d)

end OAI.NumberTheory.Langlands.WeightMonodromy
