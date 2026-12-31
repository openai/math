module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Edition.Ticket

/-!
# A reserved leg along a plain chord is realized by one actual model arrow

Compare also `Ordnance.Edition.Into.token_price` for horizontal price
compatibility across dial enlargements.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Ordnance

lemma Ordnance.Edition.passage {R : Roster} {S : Shape R} {A : Ordnance S}
    {σ τ} (E : A.Edition σ) (F : A.Edition τ)
    {r : Reed S} (p : Scan A.D r) (X : A.Cell r.layer) (Y : A.Rig)
    {m : (E.q X).Map (F.q Y.cell)}
    (h : (E.ticket X p).Pass (F.chart.booking Y) m) :
    ∃ a : X.Arrow Y.cell, Turns p a ∧ E.token F m.base a = m := by
  rcases h with ⟨lift⟩
  have i : (F.chart.booking Y).atRig Y .id := by
    refine ⟨.refl _, ?_⟩
    rw [Rig.Arrow.transplant_refl]
    rfl
  obtain ⟨a,t,e⟩ := lift i
  exact ⟨a,t, Counter.Map.ext rfl e⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
