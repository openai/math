module

public import OAI.NumberTheory.Langlands.LatticeModifications.Piazza.Cell
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Squeeze
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Charge
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps

/-!
# Two monotonicity facts about OrdLE
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

namespace Piazza.Cell

open Supply PIT Filter _root_.OAI.NumberTheory.Langlands.LatticeModifications.Union

set_option autoImplicit false

variable {I : Type} {M : Machine I} {p : Lamps M}
  {s : Station I} {x : Qty} {P Q : Plate p} {ι : Type*} {f g : ι → Plate p}

lemma push (δ : Scalars p) (h : OrdLE s x P Q) :
    OrdLE s x (P.push δ) (Q.push δ) := by
  intro A m hm
  have pos : ∀ i, 0 ≤ s.unit m i := fun i => ((s.s i).unit_pos _).le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h _ _ hm)
    (fun i => div_nonneg ((p i).gap_nonneg ..) (pos i)) (fun i => ?_)
  exact div_le_div_of_nonneg_right ((p i).gap_push ..) (pos i)

lemma meet_mono (h : ∀ i, OrdLE s x (f i) (g i)) (a : Finset ι) :
    OrdLE s x (meet a f) (meet a g) := by
  apply le_meet
  intro i hi
  exact trans (of_le fun _ _ => Finset.inf_le hi) (h i)

end Piazza.Cell
end OAI.NumberTheory.Langlands.LatticeModifications
