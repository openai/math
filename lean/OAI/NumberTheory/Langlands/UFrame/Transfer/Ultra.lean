module

public import OAI.NumberTheory.Langlands.UFrame.Transfer.Tactic

/-!
# Basic rules for `ultra`
-/

public section

open Filter

namespace OAI.NumberTheory.Langlands.UFrame

attribute [ultra_rule] cls_eq std_def Germ.eq_cls_rep map_cls map₂_cls app_cls
  holds_cls pred_cls rel_cls

namespace Transfer

variable {I : Type*} (U : UFrame I) (p q : I → Prop)

@[ultra_rule]
lemma and_rule : ((∀ᶠ i in U.f, p i) ∧ ∀ᶠ i in U.f, q i) ↔
    ∀ᶠ i in U.f, p i ∧ q i := eventually_and.symm

@[ultra_rule]
lemma or_rule : ((∀ᶠ i in U.f, p i) ∨ ∀ᶠ i in U.f, q i) ↔
    ∀ᶠ i in U.f, p i ∨ q i := Ultrafilter.eventually_or.symm

@[ultra_rule]
lemma not_rule : (¬ ∀ᶠ i in U.f, p i) ↔ ∀ᶠ i in U.f, ¬ p i :=
  Ultrafilter.eventually_not.symm

@[ultra_rule]
lemma iff_rule : ((∀ᶠ i in U.f, p i) ↔ ∀ᶠ i in U.f, q i) ↔
    ∀ᶠ i in U.f, p i ↔ q i := by
  simp only [iff_iff_implies_and_implies, eventually_and, Ultrafilter.eventually_imp]

@[ultra_rule]
lemma ne_rule {X : I → Type*} (x y : ∀ i, X i) :
    U.cls x ≠ U.cls y ↔ ∀ᶠ i in U.f, x i ≠ y i := by
  rw [Ne, cls_eq, ← Ultrafilter.eventually_not]

end Transfer
end OAI.NumberTheory.Langlands.UFrame
