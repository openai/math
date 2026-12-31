module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Carry
public import OAI.NumberTheory.Langlands.LatticeModifications.Gadget.Star
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.Combinatorics.Langlands.GapSup

/-!
# Rectangular cost and Hall tickets

Two inequalities:

* augmenting a star by more stock, the fee cannot increase
  more than rectangle cost for that stock;
* any diver through (smaller) stock with high fee at top
  implies arbitrary rectangles recover the expected charge,
  up to carry costs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian

namespace Tickets

open Combinatorics.Langlands

open Mirror
open scoped Ac

variable {g : Gear} {X Y Z E F : g.N} (f : Mor (X ⊗ₒ Y) Z) (C : g.c.Cut Z)

def both (U : g.c.Cut (X ⊗ₒ E)) (S : g.c.Cut (Y ⊗ₒ F)) :=
  g.c.cost (g.g.rect U S) (Palet.swim f E F) (g.c.wr C (E ⊗ₒ F))

lemma firstWr (A : g.c.Cut X) (S : g.c.Cut (Y ⊗ₒ F)) (he : g.c.rank E = 1) :
    both f C (g.c.wr A E) S = costR A S f C := by
  unfold both costR
  rw [← mul_one (g.c.cost (g.g.rect A S) ..), ← he, ← g.c.cost_wr]
  have a := ((g.g.assoc A (⊤ : g.c.Cut E) S).seq
    (Gadget.moves_rect (g.c.moves_aid A) (g.g.braid _ S))).seq (g.g.assoc_wr A S E).inv
  have c := (g.c.wl_wr C (tBraid E F).hom_isIso).seq (g.c.assoc_wr_wr C ..).inv
  apply a.cost c
  unfold Palet.swim Palet.plug powerR
  strings

variable {U V : g.c.Cut (X ⊗ₒ E)} {S T : g.c.Cut (Y ⊗ₒ F)}

lemma mono (le : U ≤ V) (st : S ≤ T) : both f C U S ≤ both f C V T :=
  g.c.cost_mono _ (g.g.rect_mono le st) le_rfl

lemma moreLeft : both f C (U ⊔ V) S ≤ both f C U S + both f C V S := by
  simp only [both, Palet.cost_gap_comap, g.g.sup_rect]
  exact gap_sup₂_left ..

lemma moreRight : both f C U (S ⊔ T) ≤ both f C U S + both f C U T := by
  simp only [both, Palet.cost_gap_comap, g.g.rect_sup]
  exact gap_sup₂_left ..

variable {x y : Spigot Y}

lemma augment (A : g.c.Cut X) (hx : g.g.Star F S x) (d : g.c.Dives F (S ⊔ T) y) :
    g.c.fee y A f C ≤ g.c.fee x A f C + costR A T f C := by
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨E, U, hu, rk, t⟩ := hx.sharp A f C he
  refine (Gadget.fee_le_ticket d f C rk hu).trans ?_
  change _ + both f C U (S ⊔ T) ≤ _
  rw [add_right_comm (g.c.fee ..)]
  refine le_trans ?_ (add_le_add t le_rfl)
  unfold Gadget.ticket
  rw [add_assoc, ← firstWr f C A T rk]
  exact add_le_add le_rfl ((moreRight ..).trans (add_le_add le_rfl (mono _ _ hu le_rfl)))

lemma reclaim (A : g.c.Cut X) (d : g.c.Dives F S x) (st : S ≤ T) (rk : g.c.rank E = 1) :
    gap U (g.c.wr A E) -
      gap (g.c.map (Palet.swim f E F) (g.g.rect U T)) (g.c.wr C _) ≤
    (gap ⊤ A - g.c.fee x ⊤ f C) + costR A S f C := by
  have l : U ⊔ g.c.wr A E ≤ g.c.wr ⊤ E := by rw [g.c.wr_top]; exact le_top
  have h := Gadget.fee_le_ticket d f C rk l
  have t : both f C (U ⊔ g.c.wr A E) S ≤ both f C U T + costR A S f C := by
    rw [← firstWr f C A S rk]
    exact (moreLeft ..).trans (add_le_add (mono _ _ le_rfl st) le_rfl)
  change _ ≤ _ + both f C _ _ at h
  rw [← g.c.cost_gap, g.c.gap_join, g.c.size_wr, rk, mul_one, g.c.gap_join, top_sup_eq]
  change _ - both f C U T ≤ _
  linarith

end Tickets

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian
