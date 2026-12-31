module

public import OAI.NumberTheory.Langlands.ComparisonLabelBasic
public import OAI.NumberTheory.Langlands.FRep.ArithmeticMatch
public import OAI.NumberTheory.Langlands.FRep.Conjugate
import OAI.NumberTheory.Langlands.FRep.ArithmeticBasic
import OAI.NumberTheory.Langlands.FRep.OK
import OAI.NumberTheory.Langlands.RootBound
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.TateBasic

/-!
# Arithmetic duals from weights for simples
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open FRep

variable [RecognitionTheorem] [ConstituentFieldTheorem]

theorem dual_proof
    (weights : ∀ {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
        {X : FRep (QpBar p) (AbsGal F)} {ι E β},
        X.TraceOK → X.Simple → X.IntegralBound ι E β → ∃ w, X.GoodWeight w) :
    ArithmeticDual where
  dual := by
    intro F _ _ p _ X ι h hx
    refine hx.semisimple.induction (P := fun A => A.Embeds X → A.dual.Arithmetic ι)
      ?_ ?_ ?_ (.refl _)
    · intro _ _ e ih h
      exact (ih (e.embeds.trans h)).iso e.dual
    · exact fun _ => arithmetic_zero.iso dual_zero.symm
    · intro A B sa _ ih e
      have a : A.Embeds X := (ses_prod ..).embeds.trans e
      have b : B.Embeds X :=
        (ses_prod ..).embeds.trans ((prod_comm ..).embeds.trans e)
      suffices ha : A.dual.Arithmetic ι from
        (ha.prod (ih b)).iso (dual_prod ..).symm
      have ok := hx.of_embeds a
      have ha := h.of_subquotient hx a.isSubquotient
      obtain ⟨d, E, β, r⟩ := (ha.eventually_recognized ok).exists
      have i := r.integralBound (ok.tate d).2
      obtain ⟨w, hw⟩ := weights (ok.tate d) (sa.twist _) i
      obtain ⟨_, ht⟩ := i.conjugate_dual hw
      rw [dual_tate, tate_tate] at ht
      exact ⟨_, _, _, ht.arithmeticBound⟩

end OAI.NumberTheory.Langlands.WeightMonodromy
