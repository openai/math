module

public import OAI.NumberTheory.Langlands.OrdersMarks
public import OAI.NumberTheory.Langlands.RestrictBound

/-! Exact restriction of a single marker's orders. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Marks

open Sites TopologicalSpace HeckeLFunctions
open scoped CompactlySupported

variable {k : Type} [CommRing k] {C D : Display k} [IsSite C] [IsSite D]
  (F : DisplayMap C D) {X : Type} [TopologicalSpace X] {M : Marks X D}

lemma pos_transfer (s : Compacts X) (a) :
    (M.pos s a).restrict F = (M.restrict F).pos s a :=
  Frac.restrict_frac _ _

lemma Signed.transfer {s : Compacts X} {f : C_c(X, ℝ)} {I} (h : M.Signed s f I) :
    (M.restrict F).Signed s f (I.restrict F) where
  clip := by
    have a := congrArg (·.restrict F) h.clip
    rw [Frac.restrict_mul] at a
    erw [pos_transfer] at a
    exact a
  diff := by
    obtain ⟨a,b,ha,hb,e,E⟩ := h.diff
    refine ⟨a,b,ha,hb,e,?_⟩
    have d := congrArg (·.restrict F) E
    rw [Frac.restrict_mul, pos_transfer, pos_transfer] at d
    exact d

variable (h : M.Fracs)
include h

lemma frac_transfer (h' : (M.restrict F).Fracs) (s : Compacts X) (f : C_c(X, ℝ)) :
    (M.frac s f).restrict F = (M.restrict F).frac s f := by
  by_cases ha : ∃ I, M.Signed s f I
  · obtain ⟨I,hi⟩ := ha
    rw [h.frac_unique hi]
    exact (h'.frac_unique (hi.transfer F)).symm
  · have hb : ¬ ∃ I, (M.restrict F).Signed s f I := by
      rintro ⟨I,hi⟩
      obtain ⟨a,b,ha',hb,e,_⟩ := hi.diff
      exact ha ⟨_,(h.signed_of_diff ha' hb e).1⟩
    unfold frac
    rw [dite_eq_right ha, dite_eq_right hb]
    exact Frac.restrict_one _

public lemma orders_restrict {M' : Marks X C} (h' : M'.Fracs) (e : M.restrict F = M') :
    M.orders.restrict F = M'.orders := by
  subst M'
  exact congrArg (Orders.mk (Compacts X) ccSupport (M.restrict F).patch)
    (funext fun s => funext fun f => frac_transfer F h h' s f)

public lemma orders_reflects [IsSiteMap F] : M.orders.Reflects F := by
  apply Orders.reflects_generated
  intro s
  change (M.frac s 0).LocallyGenerated
  rw [h.frac_zero]
  intro Y
  exact .all fun _ _ => Display.Eqn.frac_generatedAt ..

end OAI.NumberTheory.Langlands.FundamentalCurve.Marks
