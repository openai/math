module

public import OAI.NumberTheory.Langlands.PPTerm.Cost
public import OAI.NumberTheory.Langlands.PPLength
import OAI.NumberTheory.Langlands.CutsGap

/-!
# Gap and distance bounded by total input costs
-/

public section

namespace OAI.NumberTheory.Langlands.RawPP.Length.Mono

universe u v
variable {C : Ac.{u}} {V : C → Type v} {X : C} {S : PP C}
variable {G : Type} [AddCommGroup G] [PartialOrder G] [IsOrderedAddMonoid G]
    {L : S.Length G} (h : L.Mono)

include h

theorem gap_eval (t : PPTerm V X) (x y : ∀ {Y}, V Y → S.pred Y) :
    L.gap (t.eval x) (t.eval y) ≤ t.cost (fun i => L.gap (x i) (y i)) := by
  induction t with
  | var => exact le_rfl
  | top | bot => simp
  | sup _ _ a b => exact (h.gap_sup ..).trans (add_le_add a b)
  | inf _ _ a b => exact (h.gap_inf ..).trans (add_le_add a b)
  | map _ _ a => exact (h.gap_map ..).trans a
  | pre _ _ a => exact (h.gap_pre ..).trans a

theorem dist_eval (t : PPTerm V X) (x y : ∀ {Y}, V Y → S.pred Y) :
    L.dist (t.eval x) (t.eval y) ≤ t.cost (fun i => L.dist (x i) (y i)) := by
  simp only [L.dist_eq, PPTerm.cost_add]
  exact add_le_add (h.gap_eval ..) (h.gap_eval ..)

end OAI.NumberTheory.Langlands.RawPP.Length.Mono
