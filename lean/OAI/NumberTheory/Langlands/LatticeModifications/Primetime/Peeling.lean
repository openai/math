module

public import OAI.NumberTheory.Langlands.LatticeModifications.Primetime.Readings
public import OAI.NumberTheory.Langlands.LatticeModifications.Salad
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Wealth

/-!
# Reading peeled credits

XP unilateral plate EP sample at any unary or at joint, using only Era-alt
on tiers at the width and lamp in question. Thus no need to compare choices
of receipt from phase to phase.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Primetime

set_option autoImplicit false

open PIT Supply Filter Cuisine Cube Sleeve
open scoped Ac Topology

open Tide

variable [Serre.Available.{0}] {J : Type} {N : J → Type}
  (W : UFrame J) (V : ∀ j, UFrame (N j)) {M : Machine (Sigma N)}

local notation "U" => W.bind V
local notation "π" => UFrame.Reindex.id (W.bind V)

theorem settles_salad
    (s : Station (Sigma N)) (same : s.U = (W.bind V)) {p : Lamps M} {vol : Qty → ℝ}
    (k : Salad s p vol) (wealth : Wealth M)
    {x : Qty} {a : Batch M.N} (ha : Swarm s x a)
    {P : Plate p} (tp : Tight s x x P P) :
    Settles (fun i => (p i).H) π (glow p a) (P.salad U x a)
      (fun j => ((sample π).plate P j).salad (V j) x (snippet π a j)) := by
  apply settles_claim W V a P
  · exact ⟨_, same ▸ ha.forms wealth⟩
  · change ∀ r, _ → morsel U p (P.claim r) = P.salad U x a
    rw [← same]
    exact fun _ => k.alt ha tp

theorem settles_peel
    (s : Station (Sigma N)) (same : s.U = (W.bind V)) {p : Lamps M}
    {S T : Finset ℕ} {vol : Qty → ℝ}
    (k : Salad (s.onSlots S) p vol) (wealth : Wealth M) (peel : Peeler s p S T)
    {x : Qty} {a : Batch M.N} (ha : Tandem s p S T x a)
    {P : Plate p} (tp : Tight (s.onSlots S) (x.onSlots S) (x.onSlots S) P P) :
    Settles (fun i => (p i).H) π (glow p a) ((P.salad U).peel S x a)
      (fun j => (((sample π).plate P j).salad (V j)).peel S x (snippet π a j)) := by
  have hs := peel.swarm ha
  obtain ⟨v, c⟩ := peel.cal
  have blur_ok : (plank U p).ok (glow p (M.blur S a)) := by
    rw [← same]
    exact c.hasRoom hs
  have ok : (plank U p).ok (glow p a) := by
    rw [← same]
    exact ha.holds
  exact (settles_salad W V (s.onSlots S) same k wealth hs tp).push
    ((M.unblur S a).map p) blur_ok ok

end OAI.NumberTheory.Langlands.LatticeModifications.Primetime
