module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fire.Fire
public import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Offer
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Carbon
import OAI.NumberTheory.Langlands.LatticeModifications.RunCost
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Pile

/-!
# Comparing pressures
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fire

open Cube Mirror
open scoped Ac

variable {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C] (G : Palet N C) {n : ℕ}
  {X : Fin n → N} {Y : Vtx n → N}

variable (f : ∀ s t j, Cube.Step s t j → Mor (Y s ⊗ₒ X j) (Y t))

lemma test (r : Mixer X) (k : ℕ) :
    G.counter.cost (diff _ (clipEdge f r) k) =
      (clipBoard f k).test G (fun _ => ⊤) (fun _ => ⊥) r / G.W := by
  unfold clipBoard Board.test Palet.charge
  simp_rw [G.wr_top,G.wr_bot,eval_clip]
  rw [(G.block_piled _).unique (G.piled_top _), (G.block_piled _).unique (G.piled_bot _)]
  rfl

variable [BoardKit]

lemma balance_beats {r r' : Mixer X} {x x'} (h : r.Runs G.rank x) (h' : r'.Runs G.rank x')
    (b : ∀ j, G.Beats (x j) (x' j)) (k) :
    balance G.counter _ (clipEdge f r) k ≤ balance G.counter _ (clipEdge f r') k := by
  have d l : G.counter.cost (diff _ (clipEdge f r') l) ≤ G.counter.cost (diff _ (clipEdge f r) l) := by
    rw [test,test]
    exact div_le_div_of_nonneg_right (BoardKit.test_le (valid_clipBoard _ _) h h' b ..) G.pos.le
  refine sub_le_sub (sub_le_sub ?_ ?_) (d k)
  · change G.rank _ ≤ G.rank _
    simp_rw [G.rank_bipro,G.isRank.tensor,h.one,h'.one]
    exact le_rfl
  · cases k
    · exact le_rfl
    · exact d _

public lemma presses_beats {α : Type} (b : Book N α)
    {Y : Fin n → Finset α} (A : Vtx n → Finset α)
    {r r' : Mixer (fun j => b.v (Y j))} {x x'}
    (h : r.Runs G.rank x) (h' : r'.Runs G.rank x') (bts : ∀ j, G.Beats (x j) (x' j)) (k) :
    presses G.counter b A r k ≤ presses G.counter b A r' k :=
  balance_beats G (fun s t j _ => b.mul (A s) (Y j) (A t)) h h' bts k

end OAI.NumberTheory.Langlands.LatticeModifications.Fire
