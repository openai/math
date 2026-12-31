module
public import OAI.NumberTheory.Langlands.Performance
public import OAI.NumberTheory.Langlands.Sealed
public import OAI.NumberTheory.Langlands.CompleteDef
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.PriceCost
import OAI.NumberTheory.Langlands.PeriodFee
import OAI.NumberTheory.Langlands.MassSplit

/-! Cost of a passive arrow is a fee. -/

public section
namespace OAI.NumberTheory.Langlands
open _root_.CategoryTheory

theorem Price.cost_zero_arrow {C : TriCat} (P : Price C) (X Y : C) :
    P.cost (0 : X ⟶ Y) = P.mass X + P.mass Y := by
  obtain ⟨g, t⟩ := C.coneObj_tri (0 : X ⟶ Y)
  obtain ⟨_, v⟩ := C.coneObj_tri g
  obtain ⟨_, h⟩ := t.zero_iff.1.mp rfl
  obtain ⟨e, _⟩ := v.iso_biprod h
  rw [P.cost_eq t, P.mass_iso e, P.mass_biprod, P.mass_susp (t.susp v), add_comm]

namespace DG.Performance
open scoped Ac

variable {D : DGCat.{0}} [Stable D] {A : Ac.{0}} [Tensor A]
  (s : Performance D A) {P : Price D.triCat} {a b : A} (f : Mor a b)

theorem atV_arrow : ∃ t : s.actor a ⟶ s.actor b, ∀ X,
    atV t X = ((s.action.rightAT f).app (D.triCat.pack X)).untri := by
  obtain ⟨t, ht⟩ := s.perform.arrow f
  refine ⟨t, fun X ↦ ?_⟩
  change _ = ((s.data.action s.sound).map (aid (D.triCat.pack X)) f).untri
  rw [Orch.action_aid_left, ← ht]
  rfl

theorem fee (ha : P.Display P (s.actor a).h) (hb : P.Display P (s.actor b).h) :
    P.Fee (fun X ↦ P.cost (((s.action.rightAT f).app (D.triCat.pack X)).untri)) := by
  obtain ⟨t, ht⟩ := s.atV_arrow f
  simp only [← ht]
  exact ha.fee_atV hb t


theorem cost_of_zero (ha : P.Display P (s.actor a).h) (hb : P.Display P (s.actor b).h)
    (X : D.Obj) (h : (s.action.rightAT f).app (D.triCat.pack X) = 0) :
    P.cost (((s.action.rightAT f).app (D.triCat.pack X)).untri) = 2 * P.mass X := by
  rw [h, Mor.untri_zero, Price.cost_zero_arrow, two_mul]
  exact congrArg₂ (· + ·) (ha.mass X) (hb.mass X)

end DG.Performance
end OAI.NumberTheory.Langlands
