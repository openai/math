module

public import OAI.NumberTheory.Langlands.Law.Spin
public import OAI.CategoryTheory.Langlands.BoxAc.LawBox
public import OAI.NumberTheory.Langlands.ActionA.ModuleRestrict
import OAI.NumberTheory.Langlands.LawObservations

/-!
# `law:twoways`

Compute external law agreement via balance on paired tests.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Law

open CategoryTheory.Langlands

open scoped Ac

variable {C A B : Ac.{0}} [Tensor A] (S : ActionA C A)

/-- The action as a functor on the box category. -/
abbrev collapse : AF (bx C A) C := BoxAc.eval S (.id C)

variable (F : AF C B)

/-- Evaluate `F(xa)`. -/
abbrev indoors := (collapse S).seq F

variable [Tensor B] (j : TFun A B)

/-- Evaluate `F(x) j(a)`. -/
abbrev outdoors := BoxAc.eval ((ActionA.regular B).restrict j) F

variable [Abel B] [Measured B]

def TwoWays : Prop :=
  observe (indoors S F) j.toAF = observe (outdoors F j) j.toAF

theorem balance_iff_box :
    IsBalanced S (observe F j.toAF) ↔
    ∀ ⦃x y⦄ (f : Mor x y),
      (len B).rk ((indoors S F).map f) = (len B).rk ((outdoors F j).map f) := by
  rw [← BoxAc.observe_eq_iff,eq_comm,funext_iff]
  refine forall_congr' fun t => ?_
  rw [observe_rk,Test.pair,Fmt.map_pair]
  rfl

theorem outdoors_balanced :
    IsBalanced (BoxAc.action C A) (observe (outdoors F j) j.toAF) := by
  intro t
  rw [observe_rk,Test.pair,Fmt.map_pair]
  exact congrFun (observeBi_iso
    (BoxAc.evalMove ((ActionA.regular B).restrict j) F)) t

theorem indoors_balanced (h : IsBalanced S (observe F j.toAF)) :
    IsBalanced (BoxAc.action C A) (observe (indoors S F) j.toAF) := by
  have hr : @TLaw.rk _ _ _ (observe F j.toAF) = (fun {_ _} f => (len B).rk (F.map f)) := by
    funext x y f; exact observe_rk ..
  exact h.pull (by rw [hr]; exact (len B).respectsSplit.map F)
    (collapse S) (BoxAc.evalMove S (.id C))

theorem twoWays_iff : TwoWays S F j ↔ IsBalanced S (observe F j.toAF) := by
  constructor
  · intro h
    apply (balance_iff_box ..).mpr
    intro x y f
    rw [← observe_rk (indoors S F) j,← observe_rk (outdoors F j) j,h]
  · intro h
    refine funext fun t => ?_
    rw [indoors_balanced _ _ _ h, outdoors_balanced,observe_rk,observe_rk]
    exact (balance_iff_box ..).mp h _

end OAI.NumberTheory.Langlands.Law

