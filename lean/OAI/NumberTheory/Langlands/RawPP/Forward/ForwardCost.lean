module

public import OAI.NumberTheory.Langlands.RawPP.Forward
public import OAI.NumberTheory.Langlands.RawPP.Length.Mono.CostBound
import OAI.NumberTheory.Langlands.CutsGap

/-!
# Approximate predicate inclusion propagated through a PP term
-/

public section

namespace OAI.NumberTheory.Langlands.RawPP.Forward

universe u v

variable {C : Ac.{u}} {S T : PP C} {X : C} {V : C → Type v}
variable (h : Forward S.toRawPP T.toRawPP)
variable {G : Type} [AddCommGroup G] [PartialOrder G] [IsOrderedAddMonoid G]
    {L : T.Length G}

theorem gap_app_eval (hm : L.Mono) (t : PPTerm V X)
    (x : ∀ {Y}, V Y → S.pred Y) (y : ∀ {Y}, V Y → T.pred Y) :
    L.gap (h (t.eval x)) (t.eval y) ≤ t.cost (fun i => L.gap (h (x i)) (y i)) := by
  refine le_trans (hm.gap_mono _ ?_) (hm.gap_eval t (fun i => h (x i)) y)
  exact h.app_eval_le t (fun _ _ => le_rfl)

end OAI.NumberTheory.Langlands.RawPP.Forward
