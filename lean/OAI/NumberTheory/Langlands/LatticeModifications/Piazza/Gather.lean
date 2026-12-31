module

public import OAI.NumberTheory.Langlands.LatticeModifications.Piazza.View
import OAI.NumberTheory.Langlands.LatticeModifications.Piazza.Cell

/-!
# Badges through binary splits
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

namespace Piazza

open ArithmeticIntersections Arith Supply Emission Solo KH Filter Moray Wall Filigree PIT _root_.OAI.NumberTheory.Langlands.LatticeModifications.Union

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S} {P : Pulp W} {I ι : Type}

/-- Split and single-badge authority imply joint authority at that width.
Like `../Union/Foyer/Pin`; split into disjoint plaque unions. -/
lemma gather {s : Foyer P I} {y : ℚ} {x : Qty} [Fintype ι] {o : ι → Ribbon P.out S}
    (c : Cuff s.wa s.U s.G s.m)
    (bu : ∀ (i : ι) (a : Finset ι), i ∉ a →
      OrdLE s.station x ⊤ ((s.badge (o i) y) ⊔ (Union.meet a (fun i => s.badge (o i) y))))
    (one : ∀ i, View s (o i) y x) :
    View s (Finset.univ.sup o) y x ∧ Junction s o y x := by
  classical
  suffices h : ∀ a : Finset ι, View s (a.sup o) y x ∧
      OrdLE s.station x (Union.meet a (fun i => s.badge (o i) y)) (s.badge (a.sup o) y) ∧
      OrdLE s.station x (s.badge (a.sup o) y) (Union.meet a (fun i => s.badge (o i) y)) by
    obtain ⟨v,f,b⟩ := h Finset.univ
    exact ⟨v,bu,f,b⟩
  intro a
  induction a using Finset.induction_on with
  | empty =>
    have e : OrdLE s.station x ⊤ (s.badge ⊥ y) := c.empty x s.H y
    exact ⟨⟨c.bottom x y, .mono Cell.refl .top e⟩, e, Cell.top⟩
  | @insert i a hi ih =>
    rw [Finset.sup_insert, Union.meet_insert]
    obtain ⟨v,f,b⟩ := ih
    have split : OrdLE s.station x ⊤ ((s.badge (o i) y) ⊔ (s.badge (a.sup o) y)) :=
      Cell.trans (bu i a hi) (Cell.sup_mono Cell.refl f)
    obtain ⟨inward,outward⟩ := c.joint (one i).shown v.shown split
    refine ⟨⟨c.sup (one i).shown v.shown, ?_⟩, Cell.trans (Cell.inf_mono Cell.refl f) inward,
      Cell.trans outward (Cell.inf_mono Cell.refl b)⟩
    exact .mono outward (.inf (.mono Cell.fst (one i).squeeze Cell.refl)
      (.mono Cell.snd v.squeeze Cell.refl)) inward

end Piazza
end OAI.NumberTheory.Langlands.LatticeModifications
