module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Grades.Rules
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Grades.Relabel
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.SpineClosure
public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.LocalWD.Canonical.GeoClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.SpineClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.ExtraClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Grades.Proof
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.TransferProof
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure.Tower

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Grades

open GlobalLanglandsGroup

open scoped Period.Canonical LocalWD.Canonical
attribute [local instance] spine

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F]

theorem operations
    {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid]
    (ι : QpBar p ≃+* ℂ) (e : ClosureHom ℚ F) :
    Rules T.K ι e := by
  have := reciprocitySpine
  have := backbone
  exact prove T.K ι e (Fun.transferCoeff T.K)

theorem relabeling {E : Type} [Field E] [NumberField E]
    (f : F →+* E) (hs : Function.Surjective f) : Relabels f := by
  obtain ⟨B, hB, T, hT⟩ := Closure.existsTower
  exact relabels (Fun.transferCoeff T.K) (Fun.haveTransfer T.K) f hs

theorem shifts {ι : QpBar p ≃+* ℂ} {X : FRep (QpBar p) (AbsGal F)} {W : Strip F}
    (h : Connects ι X W) :
    Shifts (total W) ∧ ∀ w, Shifts (W w) := by
  have := reciprocitySpine
  exact h.shifts

end OAI.NumberTheory.Langlands.GaloisReciprocity.Grades
